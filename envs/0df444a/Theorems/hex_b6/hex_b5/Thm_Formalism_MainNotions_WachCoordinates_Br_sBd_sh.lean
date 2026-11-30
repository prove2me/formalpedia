-- Prove2me | Theorems.hex_b6.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_sBd_sh
-- name    : Formalism.MainNotions.WachCoordinates.Br.sBd_sh
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:06.213579+00:00
-- url     : https://prove2.me/theorems/b6b51c3f-d8fd-4297-ac40-6703806b401d
-- title:
--   Br: s Bd sh
-- statement:
--   The Br construction uses the s Bd sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L83-L89

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {n : ℕ} (a : ZMod n)
variable [NeZero n]

theorem Formalism.MainNotions.WachCoordinates.Br.sBd_sh (l : ℕ) (H : ZMod n → ℕ) (i : ZMod n) : sBd l n (sh a H) i = sBd l n H (i - a) := by sorry
