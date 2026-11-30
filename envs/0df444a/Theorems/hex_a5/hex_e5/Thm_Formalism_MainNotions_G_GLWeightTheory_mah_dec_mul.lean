-- Prove2me | Theorems.hex_a5.hex_e5.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_dec_mul
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_dec_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:31:25.236917+00:00
-- url     : https://prove2.me/theorems/a5e506de-b3b5-597b-b79f-c087331446ab
-- title:
--   GLWeight Theory: mah dec mul
-- statement:
--   The GLWeight Theory construction uses the mah dec mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L121-L123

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_dec_mul {p : ℕ} [Fact p.Prime] {θ s s' : ℝ} {f g : ℕ → ℚ} (hθ : 0 ≤ θ)
    (hf : Dec p θ s f) (hg : Dec p θ s' g) : Dec p θ (s + s') (f * g) := by sorry
