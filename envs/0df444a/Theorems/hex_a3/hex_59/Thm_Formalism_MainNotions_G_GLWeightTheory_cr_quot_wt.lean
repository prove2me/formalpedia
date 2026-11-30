-- Prove2me | Theorems.hex_a3.hex_59.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_quot_wt
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_quot_wt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:29:48.814307+00:00
-- url     : https://prove2.me/theorems/a3597d22-58f6-586b-9ef5-c9861779de6f
-- title:
--   GLWeight Theory: cr quot wt
-- statement:
--   The GLWeight Theory construction uses the cr quot wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirIsotypicNoHigherWeight.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirIsotypicNoHigherWeight.lean#L28-L37

import Definitions.hex_4e.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicComponentLeLowerWeights
import Definitions.hex_a5.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrAevalStable
import Definitions.hex_a5.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirIsotypicNoHigherWeight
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

theorem Formalism.MainNotions.G.GLWeightTheory.cr_quot_wt (E : GLOps n K V) (Z : Submodule K V) (hZ : IsStableUnderOperators E Z) (ν : Fin n → ℤ) (x : V)
    (hx : x ∈ weightSp E ν) : Z.mkQ x ∈ weightSp (cr_quot E Z hZ) ν := by sorry
