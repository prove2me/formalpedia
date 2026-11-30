-- Prove2me | Theorems.hex_4d.hex_af.Thm_Formalism_RankGapBounds_WeightedMeanData_wmean_mono
-- name    : Formalism.RankGapBounds.WeightedMeanData.wmean_mono
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:11:02.175464+00:00
-- url     : https://prove2.me/theorems/4daf3fc8-ae7b-4cc4-8d03-947e7e5cc413
-- title:
--   Weighted Mean Data: wmean mono
-- statement:
--   The Weighted Mean Data construction uses the wmean mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean#L16-L22

import Definitions.hex_32.hex_ad.Def_Formalism_RankGapBounds_MeanBoundSecondForm
import Definitions.hex_1f.hex_dd.Def_Formalism_RankGapBounds_RankGapProofs_WeightedMeanData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
open Formalism Formalism.RankGapBounds Formalism.RankGapBounds.WeightedMeanData
noncomputable section
variable {ι : Type} [Fintype ι]

theorem Formalism.RankGapBounds.WeightedMeanData.wmean_mono {d X Y : ι → ℝ} (hd : ∀ i, 0 < d i) (h : ∀ i, X i ≤ Y i) :
    wmean d X ≤ wmean d Y := by sorry
