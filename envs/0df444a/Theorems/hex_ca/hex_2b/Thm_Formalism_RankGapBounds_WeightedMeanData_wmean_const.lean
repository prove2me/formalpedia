-- Prove2me | Theorems.hex_ca.hex_2b.Thm_Formalism_RankGapBounds_WeightedMeanData_wmean_const
-- name    : Formalism.RankGapBounds.WeightedMeanData.wmean_const
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:55:07.884794+00:00
-- url     : https://prove2.me/theorems/ca2b58df-0895-4ccc-85f3-0155f280defd
-- title:
--   Weighted Mean Data: wmean const
-- statement:
--   The Weighted Mean Data construction uses the wmean const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean#L27-L32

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

theorem Formalism.RankGapBounds.WeightedMeanData.wmean_const [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) (c : ℝ) :
    wmean d (fun _ => c) = c := by sorry
