-- Prove2me | Theorems.hex_4d.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_seg_ord
-- name    : Formalism.MainNotions.ColumnSystems.Pf.SegHyp.seg_ord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:17:00.969123+00:00
-- url     : https://prove2.me/theorems/4dc0a0d2-a409-5899-a6ab-f3e336148da6
-- title:
--   Seg Hyp: seg ord
-- statement:
--   The Seg Hyp construction uses the seg ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L436-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L436-L514

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}

theorem Formalism.MainNotions.ColumnSystems.Pf.SegHyp.seg_ord (H : SegHyp p S b' de be aS Q) {aTop : Fin s → ℕ} {b : SegBlock s r}
    (hK : Kept p r S aTop b) :
    (blockOrd p S b : ℝ) ≤ (∑ i : Fin s, min (S.bTop i : ℝ) (aS / (p : ℝ) ^ (S.d i))) +
      ((s : ℝ) + 1) * (30 * Rerr p r S b' Q) := by sorry
