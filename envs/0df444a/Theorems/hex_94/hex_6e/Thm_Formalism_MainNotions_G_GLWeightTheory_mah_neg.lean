-- Prove2me | Theorems.hex_94.hex_6e.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_neg
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:32.413068+00:00
-- url     : https://prove2.me/theorems/946e2a9c-bc1f-54bb-8366-2ee7344b1218
-- title:
--   GLWeight Theory: mah neg
-- statement:
--   The GLWeight Theory construction uses the mah neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L29-L34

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_neg (f : ℕ → ℚ) (j : ℕ) : mah (-f) j = - mah f j := by sorry
