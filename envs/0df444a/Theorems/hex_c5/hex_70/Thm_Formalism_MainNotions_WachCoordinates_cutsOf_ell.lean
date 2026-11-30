-- Prove2me | Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
-- name    : Formalism.MainNotions.WachCoordinates.cutsOf_ell
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:09:41.693051+00:00
-- url     : https://prove2.me/theorems/c570dee3-36a4-4c24-829b-3459855800ac
-- title:
--   Wach Coordinates: cuts Of ell
-- statement:
--   The Wach Coordinates construction uses the cuts Of ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L52-L53

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)

theorem Formalism.MainNotions.WachCoordinates.cutsOf_ell {n j : ℕ} {ty : ZMod n → LT} {cuts : Finset (ZMod n)}
    {arcLen : ZMod n → ℕ} (h : CutsOK n j ty cuts arcLen) : (cutsOf h).ell = arcLen := by sorry

attribute [defeq] Formalism.MainNotions.WachCoordinates.cutsOf_ell
