-- Prove2me | Theorems.hex_97.hex_22.Thm_GroundTheory_Automorphic_CuspidalSpectrum_unipOne_mem_rationalGLOne
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.unipOne_mem_rationalGLOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:03:40.244153+00:00
-- url     : https://prove2.me/theorems/972297e4-cddd-5a4e-b756-64e8f3e81891
-- title:
--   Cuspidal Spectrum: unip One mem rational GLOne
-- statement:
--   The Cuspidal Spectrum construction uses the unip One mem rational GLOne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsLintegralConstantTermL2SqLe.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsLintegralConstantTermL2SqLe.lean#L59-L64

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.unipOne_mem_rationalGLOne (r : ℕ) (ξ : unipLattice K n r) :
    unipOne K n r ξ ∈ rationalGLOne K n := by sorry
