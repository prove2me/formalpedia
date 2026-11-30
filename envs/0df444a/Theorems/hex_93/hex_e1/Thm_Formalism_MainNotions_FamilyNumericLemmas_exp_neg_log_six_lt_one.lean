-- Prove2me | Theorems.hex_93.hex_e1.Thm_Formalism_MainNotions_FamilyNumericLemmas_exp_neg_log_six_lt_one
-- name    : Formalism.MainNotions.FamilyNumericLemmas.exp_neg_log_six_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:21:21.807813+00:00
-- url     : https://prove2.me/theorems/93e1e499-e943-4f88-a0cf-0d409ebe81aa
-- title:
--   Family Numeric Lemmas: exp neg log six lt one
-- statement:
--   The Family Numeric Lemmas construction uses the exp neg log six lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FamilyStatementsLocal.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FamilyStatementsLocal.lean#L12-L14

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FamilyNumericLemmas
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Filter Topology

theorem Formalism.MainNotions.FamilyNumericLemmas.exp_neg_log_six_lt_one {c : ℝ} (hc : 0 < c) : Real.exp (-(c * Real.log 6)) < 1 := by sorry
