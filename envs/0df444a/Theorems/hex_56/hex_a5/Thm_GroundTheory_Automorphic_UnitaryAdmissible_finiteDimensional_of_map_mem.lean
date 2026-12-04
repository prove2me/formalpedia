-- Prove2me | Theorems.hex_56.hex_a5.Thm_GroundTheory_Automorphic_UnitaryAdmissible_finiteDimensional_of_map_mem
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.finiteDimensional_of_map_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:47:07.617685+00:00
-- url     : https://prove2.me/theorems/56a5df05-217b-5a3b-b000-3257fe261890
-- title:
--   Unitary Admissible: finite Dimensional of map mem
-- statement:
--   The Unitary Admissible construction uses the finite Dimensional of map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspFinite.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspFinite.lean#L39-L46

import Mathlib
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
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
open GroundTheory.Automorphic.UnitaryAdmissible
open MeasureTheory Filter Topology NumberField AutomorphicForm CuspidalSpectrum Reduction RightCosetSpace
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n

theorem GroundTheory.Automorphic.UnitaryAdmissible.finiteDimensional_of_map_mem {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] {S : Submodule ℂ M} {E : Submodule ℂ N} [FiniteDimensional ℂ E] (f : M →ₗ[ℂ] N)
    (hf : ∀ x ∈ S, f x ∈ E) (hinj : ∀ x ∈ S, f x = 0 → x = 0) : FiniteDimensional ℂ S := by sorry
