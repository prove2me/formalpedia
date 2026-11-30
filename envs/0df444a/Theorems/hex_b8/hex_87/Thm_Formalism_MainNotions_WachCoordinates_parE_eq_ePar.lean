-- Prove2me | Theorems.hex_b8.hex_87.Thm_Formalism_MainNotions_WachCoordinates_parE_eq_ePar
-- name    : Formalism.MainNotions.WachCoordinates.parE_eq_ePar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:02:34.501159+00:00
-- url     : https://prove2.me/theorems/b887dfdf-a1cc-5880-a356-d07a1341fa15
-- title:
--   Wach Coordinates: par E eq e Par
-- statement:
--   The Wach Coordinates construction uses the par E eq e Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L62-L66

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

theorem Formalism.MainNotions.WachCoordinates.parE_eq_ePar (l n : ℕ) [NeZero n] (j g h : ℕ) (H₁ H₂ : ZMod n → ℕ)
    (cuts : Finset (ZMod n)) (arcLen : ZMod n → ℕ) :
    Formalism.ExponentWindows.E.parE (sigPar l g h j) (rrPar l n H₁ H₂ cuts) g (ellMax cuts arcLen)
              (kapPar l g h (ellMax cuts arcLen)) =
      ePar l n j g h H₁ H₂ cuts arcLen := by sorry
