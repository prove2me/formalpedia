-- Prove2me | Theorems.hex_ab.hex_d3.Thm_Formalism_MainNotions_G_GLWeightTheory_rootWeight_swap_neg
-- name    : Formalism.MainNotions.G.GLWeightTheory.rootWeight_swap_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:33.177354+00:00
-- url     : https://prove2.me/theorems/abd380a2-ecb7-42ca-b10f-da104e7e3a6b
-- title:
--   GLWeight Theory: root Weight swap neg
-- statement:
--   The GLWeight Theory construction uses the root Weight swap neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorLatticeScaledMem.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorLatticeScaledMem.lean#L32-L34

import Definitions.hex_7b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DvrFractionFieldCharZeroPrime
import Definitions.hex_e1.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorLatticeScaledMem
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.rootWeight_swap_neg (a b : Fin n) : rootW b a = - rootW a b := by sorry
