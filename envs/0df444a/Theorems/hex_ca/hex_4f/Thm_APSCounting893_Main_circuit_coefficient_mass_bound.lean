-- Prove2me | Theorems.hex_ca.hex_4f.Thm_APSCounting893_Main_circuit_coefficient_mass_bound
-- name    : APSCounting893.Main.circuit_coefficient_mass_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:01.191717+00:00
-- url     : https://prove2.me/theorems/ca4fc258-d6e9-58c7-bcff-34dc9f68914d
-- title:
--   Exponential coefficient mass bound after circuit denominator clearing
-- statement:
--   Let $C$ be an arithmetic circuit with $s$ gates, and suppose every rational scalar constant has numerator absolute value and positive denominator at most an integer $H\ge1$. Interpret the circuit gatewise by integer polynomial numerator–denominator pairs, using cross multiplication. If this interpretation returns a list of pairs, every pair $(P,Q)$ in that list satisfies
--   $$\max\left\{\sum_e|[X^e]P|,\ \sum_e|[X^e]Q|\right\}\le(2H)^{2^s}.$$
--   In particular, the absolute value of every numerator or denominator coefficient has this bound, so its binary length is at most singly exponential in the circuit size and scalar bit lengths. The statement bounds the actual finite DAG computation, without expanding its output polynomials. It is the coefficient-size estimate used before the source Kronecker reduction.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, printed p. 15 / PDF p. 15, output coefficient-size bound and gatewise denominator clearing; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Explicit coefficient-mass induction for that bound.

import Definitions.hex_46.hex_1a.Def_APSCounting893_Main_IntegerCoefficientMass
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.circuit_coefficient_mass_bound {n : ℕ} (C : ArithmeticCircuit n)
    (H : ℕ) (hH : 1 ≤ H)
    (hconst : ∀ g ∈ C.gates,match g with
      | .constant cs => (cs.headD 0).num.natAbs ≤ H ∧ (cs.headD 0).den ≤ H
      | _ => True)
    (ps : List (IntegerPolynomialPair n)) (hps : integerCircuitValues C=some ps) :
    ∀ p ∈ ps,p.coefficientMass ≤ (2*H)^(2^C.gates.length) := by sorry
