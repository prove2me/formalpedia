-- Prove2me | Theorems.hex_5b.hex_d4.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_mem_Hs
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_mem_Hs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:37:26.697221+00:00
-- url     : https://prove2.me/theorems/5bd48931-43a8-5a6d-9141-c3a7f8355ea5
-- title:
--   GLWeight Theory: cr mem Hs
-- statement:
--   The GLWeight Theory construction uses the cr mem Hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightConditionFromIntegralForm.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightConditionFromIntegralForm.lean#L16-L18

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

theorem Formalism.MainNotions.G.GLWeightTheory.cr_mem_Hs (E : GLOps n K V) (lam : Fin n → ℤ) (x : V) :
    x ∈ cr_Hs E lam ↔ x ∈ weightSp E lam ∧ ∀ a b : Fin n, a < b → E a b x = 0 := by sorry
