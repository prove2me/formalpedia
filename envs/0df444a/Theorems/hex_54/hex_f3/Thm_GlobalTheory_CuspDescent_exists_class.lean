-- Prove2me | Theorems.hex_54.hex_f3.Thm_GlobalTheory_CuspDescent_exists_class
-- name    : GlobalTheory.CuspDescent.exists_class
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:35:39.859489+00:00
-- url     : https://prove2.me/theorems/54f351f0-fd6f-50a5-8ec0-f2f525bde576
-- title:
--   Cusp Descent: exists class
-- statement:
--   The Cusp Descent construction uses the exists class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModerateGrowthOfFirstMinimumAndFlowBounds.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModerateGrowthOfFirstMinimumAndFlowBounds.lean#L17-L30

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl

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

theorem GlobalTheory.CuspDescent.exists_class (G : Type) [AddCommGroup G] [Module.Finite ℤ G] :
    ∃ n : ℕ, ∀ M : ℕ, ∃ cl : G → Fin n → ZMod M, ∀ v w, cl v = cl w → ∃ u, v - w = (M : ℤ) • u := by sorry
