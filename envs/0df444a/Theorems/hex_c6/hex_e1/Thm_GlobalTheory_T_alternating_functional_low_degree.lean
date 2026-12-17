-- Prove2me | Theorems.hex_c6.hex_e1.Thm_GlobalTheory_T_alternating_functional_low_degree
-- name    : GlobalTheory.T.alternating_functional_low_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:40:26.384666+00:00
-- url     : https://prove2.me/theorems/c6e11db7-c78f-5720-af2a-dd1ce0daa27b
-- title:
--   T: alternating functional low degree
-- statement:
--   The T construction uses the alternating functional low degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingFunctionalLowDegreeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingFunctionalLowDegreeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegree
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegreeStatement
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.alternating_functional_low_degree : ∀ (n : ℕ) (ψ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ), (∀ (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℝ), ψ (MvPolynomial.rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P) → ∀ (P : MvPolynomial (Fin n) ℝ) (d : ℕ), P.IsHomogeneous d → d < ∑ i : Fin n, (i : ℕ) → ψ P = 0 := by sorry
