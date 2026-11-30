-- Prove2me | Theorems.hex_b8.hex_52.Thm_Formalism_MainNotions_G_GLWeightTheory_extremal_projector_properties
-- name    : Formalism.MainNotions.G.GLWeightTheory.extremal_projector_properties
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:30:29.415788+00:00
-- url     : https://prove2.me/theorems/b85264c8-b4f0-58d7-93e2-9a9f85912f9d
-- title:
--   GLWeight Theory: extremal projector properties
-- statement:
--   The GLWeight Theory construction uses the extremal projector properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L259-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L259-L302

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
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

theorem Formalism.MainNotions.G.GLWeightTheory.extremal_projector_properties [CharZero K] {E : GLOps n K V} (hE : IsGLRep E) (c : Fin n) (L : ℕ) (hL : DegreeZeroWeightsBounded E L) (u : V)
    (hu0 : u ∈ weightSp E 0) (hu : ∀ a b : Fin n, a < c → b < c → E a b u = 0) :
    (∀ j, j < c → E j c (extremalProjector E c L u) = 0) ∧
    (∀ a b : Fin n, a < c → b < c → E a b (extremalProjector E c L u) = 0) ∧
    extremalProjector E c L u ∈ weightSp E 0 ∧
    ∃ w : Fin n → V, extremalProjector E c L u = u + ∑ i ∈ Finset.Iio c, E c i (w i) := by sorry
