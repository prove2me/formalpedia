-- Prove2me | Theorems.hex_5f.hex_79.Thm_Formalism_MainNotions_flipTwoThree_size_bounds_of_scale
-- name    : Formalism.MainNotions.flipTwoThree.size_bounds_of_scale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:17:48.127039+00:00
-- url     : https://prove2.me/theorems/5f799ebc-fed8-4c81-b277-2d3eb8962225
-- title:
--   flip Two Three: size bounds of scale
-- statement:
--   The flip Two Three construction uses the size bounds of scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L644-L691
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L644-L691

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.size_bounds_of_scale {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 4 ≤ L.sc.x) :
    L.sc.x ^ ((2 : ℝ) / 5) ≤ D.R.m ∧ L.sc.L ≤ L.sc.x ^ ((2 : ℝ) / 5) ∧ (3 : ℝ) ≤ D.R.n ∧
    Real.log D.R.n ≤ 3 * Real.log L.sc.x ∧ Real.log D.host.q ≤ L.sc.L ∧ Real.log D.host.d ≤ L.sc.L := by sorry
