-- Prove2me | Theorems.hex_d7.hex_a8.Thm_Formalism_MainNotions_inNonzeroPlaces_recursive_iff
-- name    : Formalism.MainNotions.inNonzeroPlaces_recursive_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:11:51.739304+00:00
-- url     : https://prove2.me/theorems/d7a84723-38d1-540f-a435-f1e801cdf9b0
-- title:
--   Main Notions: in Nonzero Places recursive iff
-- statement:
--   The Main Notions construction uses the in Nonzero Places recursive iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean#L97-L100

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

theorem Formalism.MainNotions.inNonzeroPlaces_recursive_iff (D : D7) (W : Set (HeightOneSpectrum (𝓞 D.LL0)))
    (hW : ∀ w', D.what₂.muAt w' ≠ D.what₂.mu0 ↔ ∃ v ∈ W, PlaceLiesOver D w' v) (i : D.ntw.Tw) :
    D.ntw.NonzeroIndexPlace i ↔ ∃ v ∈ W, SetAt D i v := by sorry
