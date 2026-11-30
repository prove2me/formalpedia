-- Prove2me | Theorems.hex_86.hex_a7.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_ht_zero
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_ht_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:16:01.672106+00:00
-- url     : https://prove2.me/theorems/86a7247d-afad-58d4-8932-339e53cf685e
-- title:
--   GLWeight Theory: cr ht zero
-- statement:
--   The GLWeight Theory construction uses the cr ht zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L24-L24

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

theorem Formalism.MainNotions.G.GLWeightTheory.cr_ht_zero : weightHeight' (0 : Fin n → ℤ) = 0 := by sorry
