-- Prove2me | Theorems.hex_4f.hex_15.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_indicator_exists
-- name    : Formalism.MainNotions.G.GLWeightTheory.binomial_indicator_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:33:24.432738+00:00
-- url     : https://prove2.me/theorems/4f15a9db-63cd-5dbc-8314-e887f9400bf8
-- title:
--   GLWeight Theory: binomial indicator exists
-- statement:
--   The GLWeight Theory construction uses the binomial indicator exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemWeightSpaceIffDiagonalEigen.lean#L172-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemWeightSpaceIffDiagonalEigen.lean#L172-L186

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen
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

theorem Formalism.MainNotions.G.GLWeightTheory.binomial_indicator_exists [CharZero K] (E : GLOps n K V) (a : Fin n) (m : ℕ)
    (hm : ∀ ν, weightSp E ν ≠ ⊥ → ∀ a, |ν a| ≤ (m : ℤ)) (c : ℤ) :
    ∃ u ∈ binomialDiagonalSubring E, ∀ ν, ∀ x ∈ weightSp E ν, u x = if ν a = c then x else 0 := by sorry
