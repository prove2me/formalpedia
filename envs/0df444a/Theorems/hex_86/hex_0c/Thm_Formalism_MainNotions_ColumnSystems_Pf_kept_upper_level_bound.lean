-- Prove2me | Theorems.hex_86.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_upper_level_bound
-- name    : Formalism.MainNotions.ColumnSystems.Pf.kept_upper_level_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:06:42.975354+00:00
-- url     : https://prove2.me/theorems/860cfd85-003c-5264-9626-5eded0b39c9f
-- title:
--   Pf: kept upper level bound
-- statement:
--   The Pf construction uses the kept upper level bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PolyUpperBoundDelta.lean#L144-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PolyUpperBoundDelta.lean#L144-L185

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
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
variable {s r : ℕ} {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.kept_upper_level_bound (St : Std C0 Cde CE1 CE2 1 X) (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m)
    (hdig : DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b) (i : Fin (segS X.TT j))
    (hi : (X.seg C0 CE1 CE2 j).sigma ≤ (i : ℕ)) :
    (cap X.p (X.seg C0 CE1 CE2 j) b i : ℝ) +
        (X.seg C0 CE1 CE2 j).La * (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) / ((X.m : ℝ) + 1) ≤
      (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) * (1 - X.de C0 Cde / 4) := by sorry
