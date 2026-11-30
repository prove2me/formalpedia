-- Prove2me | Theorems.hex_68.hex_e8.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_of_vals
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_of_vals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:39:51.364165+00:00
-- url     : https://prove2.me/theorems/68e8c787-7c06-5f2b-9b05-f53e65a63469
-- title:
--   GLWeight Theory: mah of vals
-- statement:
--   The GLWeight Theory construction uses the mah of vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L168-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L168-L177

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_of_vals {p : ℕ} [Fact p.Prime] {r : ℝ} (N : ℕ) :
    ∀ f : ℕ → ℚ, (∀ n, PadicGe p (f n) r) → PadicGe p (mah f N) r := by sorry
