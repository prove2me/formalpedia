-- Prove2me | Theorems.hex_66.hex_3f.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_Cyc_pow_approx
-- name    : Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc.pow_approx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:58:29.562456+00:00
-- url     : https://prove2.me/theorems/663fa5ea-647f-4d0a-a9f8-a97e56e48a1b
-- title:
--   Cyc: pow approx
-- statement:
--   The Cyc construction uses the pow approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NormLtOneIffToZMod.lean#L44-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NormLtOneIffToZMod.lean#L44-L132

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
variable {l : ℕ} [hl : Fact l.Prime]

theorem Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc.pow_approx (hl2 : l ≠ 2) (u : ℤ_[l]) (hu : ‖u - 1‖ = (l : ℝ)⁻¹) (c : ℤ_[l]) (hc : ‖c - 1‖ < 1)
    (n : ℕ) : ∃ k : ℕ, ‖u ^ k - c‖ ≤ (l : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by sorry
