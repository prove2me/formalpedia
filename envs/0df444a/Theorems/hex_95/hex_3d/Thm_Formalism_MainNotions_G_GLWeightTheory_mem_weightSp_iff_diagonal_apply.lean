-- Prove2me | Theorems.hex_95.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSp_iff_diagonal_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.mem_weightSp_iff_diagonal_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:09:10.32716+00:00
-- url     : https://prove2.me/theorems/953d335f-632e-4a7a-8141-0966a69f03d4
-- title:
--   GLWeight Theory: mem weight Sp iff diagonal apply
-- statement:
--   The GLWeight Theory construction uses the mem weight Sp iff diagonal apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightSpaceEqBotOutsideSupport.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightSpaceEqBotOutsideSupport.lean#L14-L16

import Definitions.hex_4f.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CyclicSubmoduleIsSubrepresentation
import Definitions.hex_64.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightSpaceEqBotOutsideSupport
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
variable {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.mem_weightSp_iff_diagonal_apply (E : GLOps n K V) (mu : Fin n → ℤ) (x : V) :
    x ∈ weightSp E mu ↔ ∀ a, E a a x = (mu a : K) • x := by sorry
