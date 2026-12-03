-- Prove2me | Theorems.hex_9a.hex_50.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isInvariant_cuspidalL2
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.isInvariant_cuspidalL2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:03:16.000379+00:00
-- url     : https://prove2.me/theorems/9a505fdd-8e64-5225-83bc-d30aea7a1548
-- title:
--   Cuspidal Spectrum: is Invariant cuspidal L2
-- statement:
--   The Cuspidal Spectrum construction uses the is Invariant cuspidal L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsLintegralConstantTermL2SqLe.lean#L293-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsLintegralConstantTermL2SqLe.lean#L293-L302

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
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.CuspidalSpectrum.isInvariant_cuspidalL2 : (rightRegularRep Γ₁ μ).IsInvariant (cuspidalL2 μ) := by sorry
