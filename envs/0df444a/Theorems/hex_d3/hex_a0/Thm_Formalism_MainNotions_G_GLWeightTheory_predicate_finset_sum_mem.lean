-- Prove2me | Theorems.hex_d3.hex_a0.Thm_Formalism_MainNotions_G_GLWeightTheory_predicate_finset_sum_mem
-- name    : Formalism.MainNotions.G.GLWeightTheory.predicate_finset_sum_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:43:01.539276+00:00
-- url     : https://prove2.me/theorems/d3a0c669-1e2f-413d-929c-e005932be514
-- title:
--   GLWeight Theory: predicate finset sum mem
-- statement:
--   The GLWeight Theory construction uses the predicate finset sum mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowersPreserveZero.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowersPreserveZero.lean#L18-L25

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowersPreserveZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.predicate_finset_sum_mem (Q : V → Prop) (h0 : Q 0) (hadd : ∀ x y, Q x → Q y → Q (x + y)) {α : Type*}
    (s : Finset α) (f : α → V) (h : ∀ i ∈ s, Q (f i)) : Q (∑ i ∈ s, f i) := by sorry
