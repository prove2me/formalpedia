-- Prove2me | Theorems.hex_ce.hex_7b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_cw_C
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.cw_C
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:57:58.320163+00:00
-- url     : https://prove2.me/theorems/ce7b9f8d-4f7b-5e9a-ada9-f9675f4333fe
-- title:
--   Tay: cw C
-- statement:
--   The Tay construction uses the cw C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L180-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L180-L184

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay
open MvPowerSeries Finset.HasAntidiagonal
variable {σ : Type*} {A : Type*} [CommRing A]

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.cw_C (d : A →+ A) (a : A) : cw d (C a : MvPowerSeries σ A) = C (d a) := by sorry
