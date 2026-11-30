-- Prove2me | Theorems.hex_52.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_levels
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Std.levels
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:05:46.719288+00:00
-- url     : https://prove2.me/theorems/52d06a20-3e4e-4307-8da9-e48e3c1d3bdf
-- title:
--   Std: levels
-- statement:
--   The Std construction uses the levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L166-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L166-L184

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

theorem Formalism.MainNotions.ColumnSystems.Pf.Std.levels (h : Std C0 Cde CE1 CE2 H X) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) :
    (0 : ℝ) < ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) ∧
    (0 : ℝ) < (X.p : ℝ) ^ ((segDists X.TT j).get i) ∧
    ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) * (X.p : ℝ) ^ ((segDists X.TT j).get i) =
      ((X.p ^ segG X.TT j : ℕ) : ℝ) ∧
    ((X.p ^ segG X.TT j : ℕ) : ℝ) ≤ X.Q ∧
    ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) ≤ ((X.p ^ segG X.TT j : ℕ) : ℝ) := by sorry
