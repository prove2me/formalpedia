-- Prove2me | Theorems.hex_b0.hex_08.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_bin_eval
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_bin_eval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:37:08.80913+00:00
-- url     : https://prove2.me/theorems/b0088d2d-4ad4-51df-a567-8a433593d5a1
-- title:
--   GLWeight Theory: asm bin eval
-- statement:
--   The GLWeight Theory construction uses the asm bin eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L252-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L252-L255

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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_bin_eval {σ : Type*} (k : σ) (j : ℕ) (e : σ → ℕ) :
    MvPolynomial.eval (fun k => (e k : ℚ)) (asm_bin σ k j) = ((e k).choose j : ℚ) := by sorry
