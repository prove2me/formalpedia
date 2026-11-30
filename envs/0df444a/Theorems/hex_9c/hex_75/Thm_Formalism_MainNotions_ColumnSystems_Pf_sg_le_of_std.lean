-- Prove2me | Theorems.hex_9c.hex_75.Thm_Formalism_MainNotions_ColumnSystems_Pf_sg_le_of_std
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sg_le_of_std
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:17:57.215855+00:00
-- url     : https://prove2.me/theorems/9c757536-0656-4619-b1fb-5cb4677f08b1
-- title:
--   Pf: sg le of std
-- statement:
--   The Pf construction uses the sg le of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L233-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L233-L282

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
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
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.sg_le_of_std (hH : 1 ≤ H) (h : Std C0 Cde CE1 CE2 H X) (j : Fin (numSeg X.TT))
    (b : SegBlock (segS X.TT j) X.m) (aTop : Fin (segS X.TT j) → ℕ) (ha : ∀ i, (X.a : ℝ) ≤ aTop i)
    (hd : DigitsOK X.p (X.seg C0 CE1 CE2 j) aTop b) (i : Fin (segS X.TT j))
    (hsg : (b.sg i : ℝ) ≤ 2 * (X.seg C0 CE1 CE2 j).La * ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) / ((X.m : ℝ) + 1)) :
    b.sg i ≤ coarseC X.p (X.seg C0 CE1 CE2 j) aTop b i := by sorry
