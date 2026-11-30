-- Prove2me | Theorems.hex_80.hex_9f.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_iter_zero
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_iter_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:40:07.405247+00:00
-- url     : https://prove2.me/theorems/809f5ccd-47e7-4f9d-b2f6-3e0165ef7845
-- title:
--   GLWeight Theory: asm iter zero
-- statement:
--   The GLWeight Theory construction uses the asm iter zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L120-L126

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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_iter_zero (j : ℕ) : (fwdDiff 1)^[j] (fun _ : ℕ => (0 : ℚ)) = fun _ => 0 := by sorry
