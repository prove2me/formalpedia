-- Prove2me | Theorems.hex_bf.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_padicGe_prod
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_padicGe_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:29:49.12468+00:00
-- url     : https://prove2.me/theorems/bf00c282-5738-5490-95ff-50fd54b4f854
-- title:
--   GLWeight Theory: asm padic Ge prod
-- statement:
--   The GLWeight Theory construction uses the asm padic Ge prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L40-L50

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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_padicGe_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (g : ι → ℚ) (r : ι → ℝ)
    (h : ∀ i ∈ s, PadicGe p (g i) (r i)) : PadicGe p (∏ i ∈ s, g i) (∑ i ∈ s, r i) := by sorry
