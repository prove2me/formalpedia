-- Prove2me | Theorems.hex_6c.hex_1d.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_ht_add
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_ht_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:12:46.940822+00:00
-- url     : https://prove2.me/theorems/6c1da7bb-1d4e-5770-b7d5-9ec591548eae
-- title:
--   GLWeight Theory: cr ht add
-- statement:
--   The GLWeight Theory construction uses the cr ht add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L20-L22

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

theorem Formalism.MainNotions.G.GLWeightTheory.cr_ht_add (x y : Fin n → ℤ) : weightHeight' (x + y) = weightHeight' x + weightHeight' y := by sorry
