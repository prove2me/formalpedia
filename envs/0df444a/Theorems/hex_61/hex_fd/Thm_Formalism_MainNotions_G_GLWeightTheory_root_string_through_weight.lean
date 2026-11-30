-- Prove2me | Theorems.hex_61.hex_fd.Thm_Formalism_MainNotions_G_GLWeightTheory_root_string_through_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.root_string_through_weight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:40:23.908315+00:00
-- url     : https://prove2.me/theorems/61fd1727-e98f-580d-bc8f-54faeca992e9
-- title:
--   GLWeight Theory: root string through weight
-- statement:
--   The GLWeight Theory construction uses the root string through weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightDifferenceLeEllOfRep.lean#L129-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightDifferenceLeEllOfRep.lean#L129-L177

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

theorem Formalism.MainNotions.G.GLWeightTheory.root_string_through_weight [CharZero K] [FiniteDimensional K V] {E : GLOps n K V} (hE : IsGLRep E) (ν : Fin n → ℤ)
    (hν : weightSp E ν ≠ ⊥) (a b : Fin n) (hab : a ≠ b) (hpos : 0 < ν a - ν b) :
    ∃ t N : ℕ, (N : ℤ) = ν a - ν b + 2 * t ∧ weightSp E (ν + (t : ℤ) • rootW a b) ≠ ⊥ ∧
      weightSp E (ν + (t : ℤ) • rootW a b + (N : ℤ) • rootW b a) ≠ ⊥ := by sorry
