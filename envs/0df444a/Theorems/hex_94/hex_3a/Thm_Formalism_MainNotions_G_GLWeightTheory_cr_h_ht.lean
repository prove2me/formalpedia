-- Prove2me | Theorems.hex_94.hex_3a.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_h_ht
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_h_ht
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:37:22.820225+00:00
-- url     : https://prove2.me/theorems/943ae7d6-87bd-5de7-8eab-475eb236a93c
-- title:
--   GLWeight Theory: cr h ht
-- statement:
--   The GLWeight Theory construction uses the cr h ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L57-L60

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

theorem Formalism.MainNotions.G.GLWeightTheory.cr_h_ht (ν : Fin n → ℤ) : cr_h ν = ((n : ℤ) - 1) * ∑ a, ν a + 2 * weightHeight' ν := by sorry
