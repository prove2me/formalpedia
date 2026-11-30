-- Prove2me | Theorems.hex_4b.hex_f4.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_cw_X
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.cw_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:58:00.599996+00:00
-- url     : https://prove2.me/theorems/4bf4a705-8d62-5bc8-bd0a-e4f40608535a
-- title:
--   Tay: cw X
-- statement:
--   The Tay construction uses the cw X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L186-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L186-L190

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.cw_X (d : A →+ A) (h1 : d 1 = 0) (q : σ) : cw d (X q : MvPowerSeries σ A) = 0 := by sorry
