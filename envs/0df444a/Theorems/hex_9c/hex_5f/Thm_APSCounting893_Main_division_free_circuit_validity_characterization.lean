-- Prove2me | Theorems.hex_9c.hex_5f.Thm_APSCounting893_Main_division_free_circuit_validity_characterization
-- name    : APSCounting893.Main.division_free_circuit_validity_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:46:31.190151+00:00
-- url     : https://prove2.me/theorems/9c5f756f-ae05-508d-aaa9-925dc548e987
-- title:
--   Exact syntactic and semantic validity of division-free circuits over all supported fields
-- statement:
--   Let $P$ be any supported coefficient-field presentation, and let $C$ be a finite arithmetic circuit with no division gates. Its variable labels already belong to the prescribed finite input set. Then
--   $$\operatorname{ValidCircuit}_P(C)$$
--   holds if and only if all three conditions hold:
--
--   1. Every constant coordinate list is a valid scalar representation for $P$.
--   2. Each binary gate numbered $i$ reads only wires numbered strictly below $i$.
--   3. Every output wire refers to a gate of $C$.
--
--   The semantic validity predicate includes successful evaluation in the rational-function field and the existence of represented output polynomials. The equivalence therefore gives an exact syntactic test for that promise in the division-free fragment, uniformly over rational, number and finite coefficient fields.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 1.3 and Remarks 1.4–1.6, printed p. 3, circuit representations and coefficient-field extensions; Section 3.4, printed p. 15, the division-free polynomial circuit fragment used for implicit coefficient access. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the structural validity equivalence for the mission circuit semantics.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.division_free_circuit_validity_characterization (P : CoefficientPresentation)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _=>False | _=>True) :
    ValidCircuit P C ↔
      (∀ g∈C.gates,match g with | .constant cs=>P.ValidScalar cs | _=>True) ∧
      (∀ i : Fin C.gates.length,match C.gates[i] with
        | .add a b | .sub a b | .mul a b | .div a b=>a < i.val ∧ b < i.val
        | _=>True) ∧
      (∀ o∈C.outputs,o < C.gates.length) := by sorry
