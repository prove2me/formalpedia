-- Prove2me | Theorems.hex_59.hex_d5.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_dec_prod
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_dec_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:20.644774+00:00
-- url     : https://prove2.me/theorems/59d589e2-f6e4-5fc4-82a4-eb61088b29eb
-- title:
--   GLWeight Theory: asm dec prod
-- statement:
--   The GLWeight Theory construction uses the asm dec prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L145-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L145-L159

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_dec_prod {p : ℕ} [Fact p.Prime] (hM : HMul p) {θ : ℝ} (hθ : 0 ≤ θ) {ι : Type*} (s : Finset ι)
    (g : ι → ℕ → ℚ) (h : ∀ i ∈ s, Dec p θ 0 (g i)) : Dec p θ 0 (fun n => ∏ i ∈ s, g i n) := by sorry
