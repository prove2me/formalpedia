-- Prove2me | Theorems.hex_52.hex_d5.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_unit_prod
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_unit_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:26.083647+00:00
-- url     : https://prove2.me/theorems/52d59ab0-fb69-5ecc-8aad-ff9621db5759
-- title:
--   GLWeight Theory: asm unit prod
-- statement:
--   The GLWeight Theory construction uses the asm unit prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L199-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L199-L211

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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_unit_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (g : ι → ℚ)
    (h : ∀ i ∈ s, g i ≠ 0 ∧ padicValRat p (g i) = 0) :
    (∏ i ∈ s, g i) ≠ 0 ∧ padicValRat p (∏ i ∈ s, g i) = 0 := by sorry
