-- Prove2me | Theorems.hex_73.hex_91.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_newton_big
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_newton_big
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:21.089566+00:00
-- url     : https://prove2.me/theorems/73918cd0-ecbf-514a-88a0-b5d66a30bf7c
-- title:
--   GLWeight Theory: asm newton big
-- statement:
--   The GLWeight Theory construction uses the asm newton big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L30-L33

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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_newton_big (f : ℕ → ℚ) (m B : ℕ) (h : m < B) :
    f m = ∑ j ∈ range B, mah f j * (m.choose j : ℚ) := by sorry
