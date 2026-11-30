-- Prove2me | Theorems.hex_b5.hex_6c.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_unitFn_ft
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_unitFn_ft
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:27:00.551054+00:00
-- url     : https://prove2.me/theorems/b56ca801-fcc3-4708-a7db-0f1a8553148f
-- title:
--   GLWeight Theory: mah unit Fn ft
-- statement:
--   The GLWeight Theory construction uses the mah unit Fn ft property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L330-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L330-L332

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_unitFn_ft (p t rho : ℕ) :
    unitFn p ⟨t, rho, false, true⟩ = fun m => (dUnit (p ^ (t + 1)) m rho)⁻¹ := by sorry
