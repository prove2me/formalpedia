-- Prove2me | Theorems.hex_be.hex_64.Thm_Formalism_MainNotions_WachCoordinates_Br_rF_sh
-- name    : Formalism.MainNotions.WachCoordinates.Br.rF_sh
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:37.731163+00:00
-- url     : https://prove2.me/theorems/be64079e-0897-4e51-a1ff-53ddcf01b071
-- title:
--   Br: r F sh
-- statement:
--   The Br construction uses the r F sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L91-L93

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

theorem Formalism.MainNotions.WachCoordinates.Br.rF_sh (l : ℕ) (H : ZMod n → ℕ) (i : ZMod n) : rF l n (sh a H) i = rF l n H (i - a) := by sorry
