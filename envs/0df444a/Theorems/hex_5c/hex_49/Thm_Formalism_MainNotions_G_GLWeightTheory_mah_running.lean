-- Prove2me | Theorems.hex_5c.hex_49.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_running
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_running
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:43:42.57916+00:00
-- url     : https://prove2.me/theorems/5c494a17-a2ea-58d2-8b84-241bb134f088
-- title:
--   GLWeight Theory: mah running
-- statement:
--   The GLWeight Theory construction uses the mah running property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L137-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L137-L159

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_running {p : ℕ} [Fact p.Prime] {θ : ℝ} (hθ : 0 ≤ θ) (g u : ℕ → ℚ) (h0 : g 0 = 1)
    (hs : ∀ n, g (n + 1) = g n * (1 + u n)) (hu : Dec p θ θ u) : Dec p θ 0 g := by sorry
