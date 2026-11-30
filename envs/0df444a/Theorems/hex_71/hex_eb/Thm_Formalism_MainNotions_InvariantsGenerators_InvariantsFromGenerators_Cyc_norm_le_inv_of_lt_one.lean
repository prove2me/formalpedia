-- Prove2me | Theorems.hex_71.hex_eb.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_Cyc_norm_le_inv_of_lt_one
-- name    : Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc.norm_le_inv_of_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:32.518335+00:00
-- url     : https://prove2.me/theorems/71eb2acc-5645-41b7-a589-c4673757005f
-- title:
--   Cyc: norm le inv of lt one
-- statement:
--   The Cyc construction uses the norm le inv of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NormLtOneIffToZMod.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NormLtOneIffToZMod.lean#L13-L16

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

theorem Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc.norm_le_inv_of_lt_one (x : ℤ_[l]) (h : ‖x‖ < 1) : ‖x‖ ≤ (l : ℝ) ^ (-((1 : ℕ) : ℤ)) := by sorry
