-- Prove2me | Theorems.hex_d8.hex_bb.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_h_eq
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_h_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:29:45.674515+00:00
-- url     : https://prove2.me/theorems/d8bb50fa-d9b9-5c02-a6fb-e2b5ebe11c70
-- title:
--   GLWeight Theory: cr h eq
-- statement:
--   The GLWeight Theory construction uses the cr h eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L30-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L30-L55

import Definitions.hex_38.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2repResIsGLRep
import Definitions.hex_1c.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrRootMem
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
variable {n : ℕ}

theorem Formalism.MainNotions.G.GLWeightTheory.cr_h_eq (ν : Fin n → ℤ) : cr_h ν = ∑ a : Fin n, ((n : ℤ) - 1 - 2 * (a.val : ℤ)) * ν a := by sorry
