-- Prove2me | Theorems.hex_76.hex_fd.Thm_GlobalTheory_T_subst_formalGroupLawNatMultiple_eq_coboundary_sum
-- name    : GlobalTheory.T.subst_formalGroupLawNatMultiple_eq_coboundary_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:49.413505+00:00
-- url     : https://prove2.me/theorems/76fd5152-03f3-5ef5-8121-58fe2c0db440
-- title:
--   T: subst formal Group Law Nat Multiple eq coboundary sum
-- statement:
--   The T construction uses the subst formal Group Law Nat Multiple eq coboundary sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstFormalGroupLawNatMultipleEqCoboundarySumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstFormalGroupLawNatMultipleEqCoboundarySumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_95.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstFormalGroupLawNatMultipleEqCoboundarySum
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_08.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstFormalGroupLawNatMultipleEqCoboundarySumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subst_formalGroupLawNatMultiple_eq_coboundary_sum : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → ∀ (g : MvPowerSeries (Fin d) R) (n : ℕ), subst (nmul μ n) g = C (constantCoeff g) + (n : R) • g + ∑ k ∈ Finset.range n, at2 (cob1 μ g) (nmul μ k) (fun i => X i) := by sorry
