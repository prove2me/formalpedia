-- Prove2me | Theorems.hex_71.hex_20.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_dec_sum
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_dec_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:24.809671+00:00
-- url     : https://prove2.me/theorems/712085bd-f00a-5f7c-ac15-a147a3edd5d1
-- title:
--   GLWeight Theory: mah dec sum
-- statement:
--   The GLWeight Theory construction uses the mah dec sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L229-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L229-L233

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_dec_sum {p : ℕ} [Fact p.Prime] {θ s : ℝ} {ι : Type*} (t : Finset ι) (F : ι → ℕ → ℚ)
    (h : ∀ i ∈ t, Dec p θ s (F i)) : Dec p θ s (fun n => ∑ i ∈ t, F i n) := by sorry
