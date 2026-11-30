-- Prove2me | Theorems.hex_96.hex_76.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_choose
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_choose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:34.61334+00:00
-- url     : https://prove2.me/theorems/967681c1-9ee8-5ff1-896e-933e259374c5
-- title:
--   GLWeight Theory: mah choose
-- statement:
--   The GLWeight Theory construction uses the mah choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L56-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L56-L73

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_choose (l j : ℕ) : mah (fun n => (n.choose l : ℚ)) j = if j = l then 1 else 0 := by sorry
