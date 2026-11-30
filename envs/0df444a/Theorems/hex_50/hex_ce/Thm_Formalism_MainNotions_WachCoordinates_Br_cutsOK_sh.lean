-- Prove2me | Theorems.hex_50.hex_ce.Thm_Formalism_MainNotions_WachCoordinates_Br_cutsOK_sh
-- name    : Formalism.MainNotions.WachCoordinates.Br.cutsOK_sh
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:31.797695+00:00
-- url     : https://prove2.me/theorems/50ce9dd1-3520-4406-a694-8a7fc7036f59
-- title:
--   Br: cuts OK sh
-- statement:
--   The Br construction uses the cuts OK sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L33-L45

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

theorem Formalism.MainNotions.WachCoordinates.Br.cutsOK_sh {j : ℕ} {ty : ZMod n → LT} {cuts : Finset (ZMod n)} {arcLen : ZMod n → ℕ}
    (h : CutsOK n j ty cuts arcLen) : CutsOK n j (sh a ty) (shC a cuts) (sh a arcLen) := by sorry
