-- Prove2me | Theorems.hex_c7.hex_40.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAb_count
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.DYAb.count
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:33:23.069138+00:00
-- url     : https://prove2.me/theorems/c740575d-c38c-4987-8814-00997ca24a8b
-- title:
--   DYAb: count
-- statement:
--   The DYAb construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/Imports.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/Imports.lean#L34-L44

import Mathlib
import Definitions.hex_56.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.DYAb
open Finset

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.DYAb.count (e B r k : ℕ) (he : 1 ≤ e) (hk : k ≤ r) (hB : k + e * (r + 1) < B) (σ : ℝ)
    (hσ : (B : ℝ) / e ≤ σ) : ((r + 1 : ℕ) : ℝ) * (e + 1) / e ≤ σ + (r - k : ℕ) := by sorry
