-- Prove2me | Theorems.hex_58.hex_28.Thm_GlobalTheory_CuspDescent_card_le_of_class
-- name    : GlobalTheory.CuspDescent.card_le_of_class
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:20:47.103794+00:00
-- url     : https://prove2.me/theorems/58286f97-076d-5069-81e8-0f7e93d54639
-- title:
--   Cusp Descent: card le of class
-- statement:
--   The Cusp Descent construction uses the card le of class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModerateGrowthOfFirstMinimumAndFlowBounds.lean#L32-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModerateGrowthOfFirstMinimumAndFlowBounds.lean#L32-L73

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspDescent
variable {G : Type} [AddCommGroup G]

theorem GlobalTheory.CuspDescent.card_le_of_class {n M : ℕ} (hM : 0 < M) (cl : G → Fin n → ZMod M)
    (hcl : ∀ v w, cl v = cl w → ∃ u, v - w = (M : ℤ) • u) (Q : G → ℝ)
    (hsub : ∀ v w, Q (v - w) ≤ 2 * Q v + 2 * Q w) (hsm : ∀ (k : ℤ) v, Q (k • v) = (k : ℝ) ^ 2 * Q v)
    (δ η : ℝ) (hη : 4 * δ ≤ (M : ℝ) ^ 2 * η) (hT : {v | Q v < η}.Finite) :
    {v | Q v < δ}.Finite ∧ {v | Q v < δ}.ncard ≤ M ^ n * {v | Q v < η}.ncard := by sorry
