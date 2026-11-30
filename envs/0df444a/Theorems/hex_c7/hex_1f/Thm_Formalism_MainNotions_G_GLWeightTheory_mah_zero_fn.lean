-- Prove2me | Theorems.hex_c7.hex_1f.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_zero_fn
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_zero_fn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:02:48.552972+00:00
-- url     : https://prove2.me/theorems/c71f9156-92fc-55e3-a4da-6ba7b1e6675a
-- title:
--   GLWeight Theory: mah zero fn
-- statement:
--   The GLWeight Theory construction uses the mah zero fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L19-L22

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.mah_zero_fn (j : ℕ) : mah (fun _ => (0 : ℚ)) j = 0 := by sorry
