-- Prove2me | Theorems.hex_b4.hex_6a.Thm_GroundTheory_Automorphic_AutomorphicForm_map_mem_orthRel
-- name    : GroundTheory.Automorphic.AutomorphicForm.map_mem_orthRel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:02:34.02653+00:00
-- url     : https://prove2.me/theorems/b46a960f-edf7-5bf8-86b4-2177972dbb8b
-- title:
--   Automorphic Form: map mem orth Rel
-- statement:
--   The Automorphic Form construction uses the map mem orth Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean#L271-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean#L271-L277

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

theorem GroundTheory.Automorphic.AutomorphicForm.map_mem_orthRel {ι : M →ₗ[ℂ] H} {Vc U : Submodule ℂ M} {A A' : M → M}
    (hAV : ∀ x ∈ Vc, A x ∈ Vc)
    (hA : ∀ x ∈ U, ∀ y ∈ Vc, inner ℂ (ι (A' x)) (ι y) = inner ℂ (ι x) (ι (A y)))
    (hU : ∀ u ∈ U, A' u ∈ U) {v : M} (hv : v ∈ orthRel ι Vc U) : A v ∈ orthRel ι Vc U := by sorry
