-- Prove2me | Theorems.hex_cd.hex_ff.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_root_mem
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_root_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:29:48.564772+00:00
-- url     : https://prove2.me/theorems/cdff87c3-3d3f-53c6-af8b-da01fc1f8387
-- title:
--   GLWeight Theory: cr root mem
-- statement:
--   The GLWeight Theory construction uses the cr root mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L94-L95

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

theorem Formalism.MainNotions.G.GLWeightTheory.cr_root_mem (a b : Fin n) (h : a < b) : rootW a b ∈ cr_Pos n := by sorry
