-- Prove2me | Theorems.hex_89.hex_06.Thm_Formalism_MainNotions_vAdd_pos_iff_mem
-- name    : Formalism.MainNotions.vAdd_pos_iff_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:08:14.231056+00:00
-- url     : https://prove2.me/theorems/8906fb4a-cad8-587f-ae9e-2934652eb059
-- title:
--   Main Notions: v Add pos iff mem
-- statement:
--   The Main Notions construction uses the v Add pos iff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean#L39-L57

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

theorem Formalism.MainNotions.vAdd_pos_iff_mem {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K}
    (ha : a ≠ 0) : 0 < vAdd la (a : K) ↔ a ∈ la.asIdeal := by sorry
