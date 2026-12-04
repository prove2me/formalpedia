-- Prove2me | Theorems.hex_64.hex_19.Thm_GlobalTheory_T_module_length_disjoint_support
-- name    : GlobalTheory.T.module_length_disjoint_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:39:45.039083+00:00
-- url     : https://prove2.me/theorems/64191908-ea9f-5ff1-9fcd-ec4973ffad4e
-- title:
--   T: module length disjoint support
-- statement:
--   The T construction uses the module length disjoint support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleLengthDisjointSupportStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleLengthDisjointSupportStatement.lean#L8-L9

import Mathlib
import Definitions.hex_07.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleLengthDisjointSupport
import Mathlib
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_8d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleLengthDisjointSupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open GlobalTheory GlobalTheory.QCoh
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.module_length_disjoint_support : ∀ {X : Scheme.{0}} (F : X.Modules) [IsFiniteQC F] (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)] {ι : Type} [Fintype ι] (W : ι → X.Opens), support F ⊆ ⋃ i, (W i : Set X) → (∀ i j, i ≠ j → ∀ x ∈ support F, x ∈ W i → x ∉ W j) → Module.length R (sectionsOn F ⊤) = ∑ i, Module.length R (sectionsOn F (W i)) := by sorry
