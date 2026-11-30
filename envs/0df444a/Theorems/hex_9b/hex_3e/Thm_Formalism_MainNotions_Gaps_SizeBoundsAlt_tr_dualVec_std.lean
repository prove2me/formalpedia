-- Prove2me | Theorems.hex_9b.hex_3e.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_dualVec_std
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.tr_dualVec_std
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:00:43.620469+00:00
-- url     : https://prove2.me/theorems/9b3eae07-ebfc-5da5-a2a6-498c2a1625d9
-- title:
--   Size Bounds Alt: tr dual Vec std
-- statement:
--   The Size Bounds Alt construction uses the tr dual Vec std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L862-L917
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L862-L917

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.tr_dualVec_std (hT : PI.TransferenceMinima) {N : ℕ} (hN : 1 ≤ N)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin N)))
    (hs : Submodule.span ℝ (M : Set (EuclideanSpace ℝ (Fin N))) = ⊤) (Λ : ℝ) (hΛ : 0 < Λ)
    (hL : ∀ x ∈ M, x ≠ 0 → Λ ≤ ‖x‖) (B : ℝ) (hB : (N : ℝ) / Λ < B) :
    ∃ v : Fin N → EuclideanSpace ℝ (Fin N), (∀ j, v j ∈ PI.dualZ M) ∧ LinearIndependent ℝ v ∧
      ∀ j, ‖v j‖ ≤ B := by sorry
