-- Prove2me | Theorems.hex_50.hex_2a.Thm_APSCounting893_Main_number_field_rational_circuit_reduction
-- name    : APSCounting893.Main.number_field_rational_circuit_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:03:57.58859+00:00
-- url     : https://prove2.me/theorems/502ad90d-6b12-56a6-914d-a7d99c927e40
-- title:
--   A correct rational-circuit reduction of number-field APS
-- statement:
--   Let K be the number field presented by an irreducible rational polynomial f. Let C be any valid division-free arithmetic circuit over K, with arbitrary input arity. Construct the rational reduction circuit W by lifting power-basis coefficients to an extra parameter z and adding the defining equation and every weighted pole-control output, using the internal degree bound $D=2^{|L.\mathrm{gates}|}$ for the lifted circuit L.
--
--   Then W is valid and division-free over the rationals, and
--   $$
--   \operatorname{APS}_{\mathbb Q}(W)
--   \iff
--   \operatorname{APS}_{K}(C).
--   $$
--   Both predicates use image closure over the actual algebraic closure of their coefficient field. The result needs no supplied degree bound, monicity assumption, or boundedness assumption on approximate inputs.
--
--   This theorem verifies the complete actual circuit reduction. Uniform polynomial-time construction of its binary encoding remains a separate statement.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, coefficient-field extension; Theorem 3.11, printed p. 13, valuation and closure; Remarks 1.4–1.6, printed p. 3, succinct arithmetic circuits. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is a derived explicit circuit reduction implementing the number-field extension, with weighted pole control proved separately; compare coefficient lifting in AGS26 Lemma 6.8, printed p. 50.

import Definitions.hex_55.hex_cc.Def_APSCounting893_Main_NumberFieldReductionCircuit
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.number_field_rational_circuit_reduction
    (f : Polynomial ℚ) (hf : Irreducible f) {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.number f hf) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    let W := numberFieldAPSReductionCircuit f C
    ValidCircuit .rational W ∧
      (∀ g∈W.gates,match g with | .div _ _ => False | _ => True) ∧
      (PolynomialAPS .rational (circuitPolynomials .rational W) ↔
        PolynomialAPS (.number f hf) (circuitPolynomials (.number f hf) C)) := by sorry
