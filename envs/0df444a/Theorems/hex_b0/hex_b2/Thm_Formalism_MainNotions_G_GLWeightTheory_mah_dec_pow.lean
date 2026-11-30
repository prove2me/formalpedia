-- Prove2me | Theorems.hex_b0.hex_b2.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_dec_pow
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_dec_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:22.942589+00:00
-- url     : https://prove2.me/theorems/b0b25c1f-6b91-5f12-ab95-269fb201ef7f
-- title:
--   GLWeight Theory: mah dec pow
-- statement:
--   The GLWeight Theory construction uses the mah dec pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L218-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L218-L227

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_dec_pow {p : ℕ} [Fact p.Prime] {θ : ℝ} (hθ : 0 ≤ θ) {w : ℕ → ℚ} (hw : Dec p θ θ w) (i : ℕ) :
    Dec p θ (i * θ) (w ^ i) := by sorry
