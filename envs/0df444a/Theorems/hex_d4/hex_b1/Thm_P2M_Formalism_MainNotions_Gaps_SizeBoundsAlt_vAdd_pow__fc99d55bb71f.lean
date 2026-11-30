-- Prove2me | Theorems.hex_d4.hex_b1.Thm_P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_pow__fc99d55bb71f
-- name    : P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_pow__fc99d55bb71f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:03:48.464126+00:00
-- url     : https://prove2.me/theorems/d4b1fcdc-e882-5ac3-92c4-faa88a49d4d7
-- title:
--   P2 M Formalism Main Notions Gaps Size Bounds Alt v Add pow  fc99d55bb71f: P2 M Formalism Main Notions Gaps Size Bounds Alt v Add pow  fc99d55bb71f
-- statement:
--   The P2 M Formalism Main Notions Gaps Size Bounds Alt v Add pow  fc99d55bb71f construction uses the P2 M Formalism Main Notions Gaps Size Bounds Alt v Add pow  fc99d55bb71f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L73-L76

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

theorem P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_pow__fc99d55bb71f (la : HeightOneSpectrum (𝓞 K)) (x : K) (n : ℕ) : vAdd la (x ^ n) = n * vAdd la x := by sorry

alias «Formalism».«MainNotions».«Gaps».«SizeBoundsAlt».«vAdd_pow'» := P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_pow__fc99d55bb71f
