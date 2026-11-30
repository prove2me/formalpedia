-- Prove2me | Theorems.hex_91.hex_81.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_unitFn_tf
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_unitFn_tf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:05:29.191522+00:00
-- url     : https://prove2.me/theorems/9181a6b4-6f7d-4f10-a0b0-bbabd32c9a2e
-- title:
--   GLWeight Theory: mah unit Fn tf
-- statement:
--   The GLWeight Theory construction uses the mah unit Fn tf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L334-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L334-L336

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_unitFn_tf (p t rho : ℕ) :
    unitFn p ⟨t, rho, true, false⟩ = fun m => cUnit (p ^ (t + 1)) m := by sorry
