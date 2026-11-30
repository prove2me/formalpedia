-- Prove2me | Theorems.hex_c6.hex_de.Thm_Formalism_MainNotions_exists_placeOver_of_place
-- name    : Formalism.MainNotions.exists_placeOver_of_place
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:54:52.175137+00:00
-- url     : https://prove2.me/theorems/c6de49fd-8305-578e-9f52-5d557b28b9ce
-- title:
--   Main Notions: exists place Over of place
-- statement:
--   The Main Notions construction uses the exists place Over of place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean#L59-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean#L59-L95

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_fb.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGuard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField IsDedekindDomain Formalism.BasicNotions

theorem Formalism.MainNotions.exists_placeOver_of_place (D : D7) (v : HeightOneSpectrum (𝓞 D.LL0)) : ∃ w', PlaceLiesOver D w' v := by sorry
