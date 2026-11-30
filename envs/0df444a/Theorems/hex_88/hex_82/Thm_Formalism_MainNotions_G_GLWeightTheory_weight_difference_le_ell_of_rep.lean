-- Prove2me | Theorems.hex_88.hex_82.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_difference_le_ell_of_rep
-- name    : Formalism.MainNotions.G.GLWeightTheory.weight_difference_le_ell_of_rep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:37:52.154894+00:00
-- url     : https://prove2.me/theorems/88820c42-3a8b-4a4f-929f-5bebb5cd7951
-- title:
--   GLWeight Theory: weight difference le ell of rep
-- statement:
--   The GLWeight Theory construction uses the weight difference le ell of rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightDifferenceLeEllOfRep.lean#L197-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightDifferenceLeEllOfRep.lean#L197-L215

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_52.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightDifferenceLeEllOfRep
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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.weight_difference_le_ell_of_rep [CharZero K] [FiniteDimensional K V] {E : GLOps n K V} (hE : IsGLRep E) (ν : Fin n → ℤ)
    (hν : weightSp E ν ≠ ⊥) (a b : Fin n) (hab : a ≠ b) (hpos : 0 < ν a - ν b) :
    ν a - ν b ≤ (ellOf E (⊤ : Submodule K V) : ℤ) := by sorry
