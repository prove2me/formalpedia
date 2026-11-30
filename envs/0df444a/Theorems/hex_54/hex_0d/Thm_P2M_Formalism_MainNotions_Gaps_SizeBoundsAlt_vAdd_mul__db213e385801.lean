-- Prove2me | Theorems.hex_54.hex_0d.Thm_P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_mul__db213e385801
-- name    : P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_mul__db213e385801
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:03:47.976605+00:00
-- url     : https://prove2.me/theorems/540d74af-3eb6-5f51-a478-e38cb8839c31
-- title:
--   P2 M Formalism Main Notions Gaps Size Bounds Alt v Add mul  db213e385801: P2 M Formalism Main Notions Gaps Size Bounds Alt v Add mul  db213e385801
-- statement:
--   The P2 M Formalism Main Notions Gaps Size Bounds Alt v Add mul  db213e385801 construction uses the P2 M Formalism Main Notions Gaps Size Bounds Alt v Add mul  db213e385801 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L67-L71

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
variable {K : Type} [Field K] [NumberField K]

theorem P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_mul__db213e385801 (la : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd la (x * y) = vAdd la x + vAdd la y := by sorry

alias «Formalism».«MainNotions».«Gaps».«SizeBoundsAlt».«vAdd_mul'» := P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_mul__db213e385801
