-- Prove2me | Theorems.hex_8e.hex_87.Thm_Formalism_MainNotions_nonzeroIndexPlace_iff_exists_setAt
-- name    : Formalism.MainNotions.nonzeroIndexPlace_iff_exists_setAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:07:02.71595+00:00
-- url     : https://prove2.me/theorems/8e87e542-bac4-5cd6-bae1-be1c6cc27179
-- title:
--   Main Notions: nonzero Index Place iff exists set At
-- statement:
--   The Main Notions construction uses the nonzero Index Place iff exists set At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean#L16-L26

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

theorem Formalism.MainNotions.nonzeroIndexPlace_iff_exists_setAt (D : D7) (W : Set (HeightOneSpectrum (𝓞 D.LL0)))
    (hW : ∀ w', D.what₂.muAt w' ≠ D.what₂.mu0 ↔ ∃ v ∈ W, PlaceLiesOver D w' v)
    (hExt : ∀ v ∈ W, ∃ w', PlaceLiesOver D w' v) (i : D.ntw.Tw) :
    D.ntw.NonzeroIndexPlace i ↔ ∃ v ∈ W, SetAt D i v := by sorry
