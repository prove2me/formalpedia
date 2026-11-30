-- Prove2me | Theorems.hex_83.hex_c3.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_ratio
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_ratio
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:25.883484+00:00
-- url     : https://prove2.me/theorems/83c344f9-da22-5c15-83ba-97bbe1e519e1
-- title:
--   GLWeight Theory: asm ratio
-- statement:
--   The GLWeight Theory construction uses the asm ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L301-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L301-L312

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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_ratio (p : ℕ) (hp : p.Prime) {σ : Type*} [Fintype σ] (t rho : σ → ℕ)
    (hr : ∀ k, rho k < p ^ (t k + 1)) (e' : σ → ℕ) :
    ((∏ k, (((rho k + p ^ (t k + 1) * e' k).factorial : ℕ) : ℚ)) /
      (∏ k, ((rho k).factorial : ℚ) * ((e' k).factorial : ℚ) * ((p ^ (t k + 1)).factorial : ℚ) ^ (e' k))) =
    ∏ k, cUnit (p ^ (t k + 1)) (e' k) * dUnit (p ^ (t k + 1)) (e' k) (rho k) := by sorry
