-- Prove2me | Theorems.hex_85.hex_4b.Thm_Formalism_MainNotions_G_GLWeightTheory_projector_factor_sub_mem_nMinus
-- name    : Formalism.MainNotions.G.GLWeightTheory.projector_factor_sub_mem_nMinus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:35.697438+00:00
-- url     : https://prove2.me/theorems/854bec1f-8d22-5385-985e-29e396471809
-- title:
--   GLWeight Theory: projector factor sub mem n Minus
-- statement:
--   The GLWeight Theory construction uses the projector factor sub mem n Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L89-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L89-L105

import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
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

theorem Formalism.MainNotions.G.GLWeightTheory.projector_factor_sub_mem_nMinus (E : GLOps n K V) (mu : Fin n → ℤ) {a b : Fin n} (hab : a < b) (T : ℕ) (x : V) :
    ppFac E mu a b T x - x ∈ nMinus E := by sorry
