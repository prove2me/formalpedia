-- Prove2me | Theorems.hex_6e.hex_03.Thm_Formalism_MainNotions_ColumnSystems_Pf_base_exponent_le_a
-- name    : Formalism.MainNotions.ColumnSystems.Pf.base_exponent_le_a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:48:01.066143+00:00
-- url     : https://prove2.me/theorems/6e03a1e3-0caf-495b-95e1-e01c4ff6d8e2
-- title:
--   Pf: base exponent le a
-- statement:
--   The Pf construction uses the base exponent le a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L32-L40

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

theorem Formalism.MainNotions.ColumnSystems.Pf.base_exponent_le_a (p : ℕ) (hp : 0 < p) (S : SegData s) (hE : 0 ≤ S.E0) :
    (S.A0 p : ℝ) ≤ (S.a : ℝ) / (p : ℝ) ^ S.G := by sorry
