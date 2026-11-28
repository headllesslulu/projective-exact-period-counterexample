# Projective Exact-Period Conjecture Counterexample

A disproof of Conjecture 6.1 from Benedetto et al.,
*Current Trends and Open Problems in Arithmetic Dynamics* (2019).

## Main Result

Consider the quadratic projective morphism

f([X:Y:Z]) = [X²:Y²:Z² + XZ].

The number of distinct geometric fixed points of its nth
iterate is exactly

#Fix(fⁿ) = 4ⁿ + 1.

Möbius inversion determines the exact-period point count.

This contradicts the published conjecture and its naturally
corrected fixed-point counting formulation at every
positive period.

## Mathematical Mechanism

- Projective coordinate decomposition
- Common-exponent compression
- Parabolic polynomial dynamics
- Persistent root multiplicity
- Möbius inversion

## Formal Verification

The full disproof through arbitrarily large prime periods
is verified in Lean 4.24.0 with Mathlib, without sorry.

Main formal declarations:

- published_conjecture_false
- corrected_conjecture_false
- wrong_for_every_prime
- counterexamples_in_every_progression

The manuscript additionally proves the exact counting
formula for every positive period.

## Repository Contents

- Projective_Exact_Period_Counterexample.pdf
- ExactPeriodConjectureCounterexample.lean
- LICENSE
- README.md

## Verification

Run in a compatible Mathlib project:

    lake env lean ExactPeriodConjectureCounterexample.lean

## Original Conjecture

R. Benedetto et al.,
Current Trends and Open Problems in Arithmetic Dynamics,
Bulletin of the American Mathematical Society 56 (2019),
611–685, Conjecture 6.1.

https://doi.org/10.1090/bull/1665

## Research Status

Complete counterexample to the published conjecture.

