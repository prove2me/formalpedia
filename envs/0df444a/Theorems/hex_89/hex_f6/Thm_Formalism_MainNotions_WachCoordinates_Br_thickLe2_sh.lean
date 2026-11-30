-- Prove2me | Theorems.hex_89.hex_f6.Thm_Formalism_MainNotions_WachCoordinates_Br_thickLe2_sh
-- name    : Formalism.MainNotions.WachCoordinates.Br.thickLe2_sh
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:53.528302+00:00
-- url     : https://prove2.me/theorems/89f61517-f862-4264-85f1-bc7876a57ea8
-- title:
--   Br: thick Le2 sh
-- statement:
--   The Br construction uses the thick Le2 sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L56-L60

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

theorem Formalism.MainNotions.WachCoordinates.Br.thickLe2_sh {ty : ZMod n → LT} {cuts : Finset (ZMod n)} {arcLen : ZMod n → ℕ}
    (h : ThickLe2 ty cuts arcLen) : ThickLe2 (sh a ty) (shC a cuts) (sh a arcLen) := by sorry
