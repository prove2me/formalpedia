-- Prove2me | Theorems.hex_48.hex_cc.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_compl
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_compl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:29:47.290512+00:00
-- url     : https://prove2.me/theorems/48cc0857-7729-514a-9727-b3634c1bc0e4
-- title:
--   GLWeight Theory: cr compl
-- statement:
--   The GLWeight Theory construction uses the cr compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightConditionFromIntegralForm.lean#L20-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightConditionFromIntegralForm.lean#L20-L92

import Definitions.hex_c1.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrLift
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.cr_compl [CharZero K] [FiniteDimensional K V] (E : GLOps n K V) (hR : SatisfiesGLRelations E)
    (hT : (⨆ ν, weightSp E ν) = ⊤) (W : Submodule K V) (hW : IsStableUnderOperators E W) :
    ∃ W' : Submodule K V, IsCompl W W' ∧ IsStableUnderOperators E W' := by sorry
