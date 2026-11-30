-- Prove2me | Theorems.hex_b9.hex_f1.Thm_GlobalTheory_shrink_nbhd_generise_centre
-- name    : GlobalTheory.shrink_nbhd_generise_centre
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:52.098829+00:00
-- url     : https://prove2.me/theorems/b9f15584-90e0-4245-b525-89159c57c897
-- title:
--   Global Theory: shrink nbhd generise centre
-- statement:
--   The Global Theory construction uses the shrink nbhd generise centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOpenAvoidingNonGeneric.lean#L6-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOpenAvoidingNonGeneric.lean#L6-L47

import Mathlib
import Definitions.hex_44.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenAvoidingNonGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open GlobalTheory

theorem GlobalTheory.shrink_nbhd_generise_centre : ∀ (X : Scheme.{0}) [IsLocallyNoetherian X] (P : X → Prop) (G : Set X),
    IsOpen G → ∀ (U : X.Opens) (z : X), z ∈ U → (∀ q ∈ U, P q → ∀ η : X, η ⤳ q → η ≠ q → η ∈ G) →
      ∃ V : X.Opens, V ≤ U ∧ z ∈ V ∧ ∀ q ∈ V, P q → q ∈ G ∨ q ⤳ z := by sorry
