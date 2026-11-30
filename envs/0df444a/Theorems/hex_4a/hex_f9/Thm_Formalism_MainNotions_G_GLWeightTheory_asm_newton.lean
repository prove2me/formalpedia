-- Prove2me | Theorems.hex_4a.hex_f9.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_newton
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_newton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:29:48.181056+00:00
-- url     : https://prove2.me/theorems/4af9a6d9-7962-580e-b3c0-bee3c33a085b
-- title:
--   GLWeight Theory: asm newton
-- statement:
--   The GLWeight Theory construction uses the asm newton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L11-L17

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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_newton (f : ℕ → ℚ) (m : ℕ) :
    f m = ∑ j ∈ range (m + 1), mah f j * (m.choose j : ℚ) := by sorry
