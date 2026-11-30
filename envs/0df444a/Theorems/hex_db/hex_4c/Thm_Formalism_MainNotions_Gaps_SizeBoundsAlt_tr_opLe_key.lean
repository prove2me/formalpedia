-- Prove2me | Theorems.hex_db.hex_4c.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_opLe_key
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.tr_opLe_key
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:02:16.909236+00:00
-- url     : https://prove2.me/theorems/db4c9fbb-7d84-5036-8072-0da2523f7a3b
-- title:
--   Size Bounds Alt: tr op Le key
-- statement:
--   The Size Bounds Alt construction uses the tr op Le key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1110-L1131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L1110-L1131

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
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
variable {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ}

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.tr_opLe_key (Hm : Herm N2 dH) (y : TrW K dH)
    (hreal : ∀ g, (((∑ σ : K →+* ℂ, tr_psi Hm y σ g).re : ℝ) : ℂ) = ∑ σ : K →+* ℂ, tr_psi Hm y σ g)
    (cf : V →ₗ[K] K) (hcf : ∀ g, ((Algebra.trace ℚ K (cf g) : ℚ) : ℝ) = inner ℝ (tr_iota Hm g) y)
    (σ : K →+* ℂ) (f : V) : σ (cf f) = tr_psi Hm y σ f := by sorry
