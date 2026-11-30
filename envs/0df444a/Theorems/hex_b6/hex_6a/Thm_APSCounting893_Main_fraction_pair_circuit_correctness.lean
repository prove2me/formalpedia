-- Prove2me | Theorems.hex_b6.hex_6a.Thm_APSCounting893_Main_fraction_pair_circuit_correctness
-- name    : APSCounting893.Main.fraction_pair_circuit_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:30:56.913418+00:00
-- url     : https://prove2.me/theorems/b66a432a-8587-5158-90e0-015bbf1e6ac8
-- title:
--   A linear-size division-free circuit realizes all numerator and denominator pairs
-- statement:
--   Let $C$ be a valid arithmetic circuit over any supported coefficient presentation $P$, with $s$ gates and output polynomials $f_1,\ldots,f_m$. Let $D$ be the explicit numerator/denominator circuit constructor, emitting the pair $(N_i,D_i)$ in that order for each original output. Then $D$ is a valid division-free arithmetic circuit, and
--   $$
--   |D.\mathrm{gates}|\le1+4s,\qquad
--   D_i\ne0,\qquad N_i=D_i f_i\quad(1\le i\le m).
--   $$
--   The identities are polynomial identities over the actual constructed coefficient field. Validity includes legal scalar coordinates, well-defined fraction-field circuit evaluation and polynomial outputs. The statement allows shared gates, division gates and exponential expanded polynomial degree in the original circuit. It holds uniformly over rational, number-field and finite-field presentations, including every characteristic.
--
--   This is the gate-by-gate denominator-clearing stage used to implement the common-denominator APS reduction of Remark 1.5 without expanding the represented polynomials.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 1.5 (Division Gates), printed p. 3; field extensions in Remarks 1.6 and 6.7, pp. 3 and 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_f7.hex_6a.Def_APSCounting893_Main_FractionCircuitBuilder
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.fraction_pair_circuit_correctness {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C) :
    let D := fractionPairCircuit C
    ValidCircuit P D ∧
      (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
      D.gates.length ≤ 1+4*C.gates.length ∧
      ∀ j : Fin C.outputs.length,
        circuitPolynomials P D (fractionDenominatorOutput C j)≠0 ∧
        circuitPolynomials P D (fractionNumeratorOutput C j)=
          circuitPolynomials P D (fractionDenominatorOutput C j)*circuitPolynomials P C j := by sorry
