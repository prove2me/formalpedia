-- Prove2me | Theorems.hex_6a.hex_dc.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_prodLe
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_prodLe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:31:27.09943+00:00
-- url     : https://prove2.me/theorems/6adcac61-7de2-5f40-9ba9-cd69607f7101
-- title:
--   GLWeight Theory: mah prod Le
-- statement:
--   The GLWeight Theory construction uses the mah prod Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L98-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L98-L119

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_prodLe {p : ℕ} [Fact p.Prime] {θ : ℝ} (hθ : 0 ≤ θ) (N : ℕ) :
    ∀ (s s' : ℝ) (f g : ℕ → ℚ), DecLe p θ s N f → DecLe p θ s' N g →
      PadicGe p (mah (f * g) N) (θ * N + (s + s')) := by sorry
