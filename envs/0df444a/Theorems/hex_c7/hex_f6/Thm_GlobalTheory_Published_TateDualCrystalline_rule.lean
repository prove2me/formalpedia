-- Prove2me | Theorems.hex_c7.hex_f6.Thm_GlobalTheory_Published_TateDualCrystalline_rule
-- name    : GlobalTheory.Published.TateDualCrystalline.rule
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:09:46.22058+00:00
-- url     : https://prove2.me/theorems/c7f6b7fc-b4ca-414f-82c1-d163d86ebe77
-- title:
--   Tate Dual Crystalline: rule
-- statement:
--   The Tate Dual Crystalline construction uses the rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/TateDualCrystalline.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/TateDualCrystalline.lean#L50-L52

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published
open Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem GlobalTheory.Published.TateDualCrystalline.rule (h : TateDualCrystalline) {l : ℕ} [Fact l.Prime] {P : LocPrime l}
    {AI : LocAinf l P} (T : LocTied l P AI) (K : FinExt l) : GlobalTheory.HTW.TateDualRule (P.PD K) := by sorry
