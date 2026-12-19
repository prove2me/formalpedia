-- Prove2me | Theorems.hex_74.hex_f0.Thm_GroundTheory_Automorphic_CuspidalSpectrum_cuspToL2_sigma
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.cuspToL2_sigma
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:18:55.715483+00:00
-- url     : https://prove2.me/theorems/74f07879-6b29-5858-87f1-ee208938c84f
-- title:
--   Cuspidal Spectrum: cusp To L2 sigma
-- statement:
--   The Cuspidal Spectrum construction uses the cusp To L2 sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CuspSmooth.lean#L155-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CuspSmooth.lean#L155-L165

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_b3.hex_74.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CuspSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction RightCosetSpace UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
set_option maxHeartbeats 2000000

theorem GroundTheory.Automorphic.CuspidalSpectrum.cuspToL2_sigma (k : archCompact K n) {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n) :
    cuspVecL μ ((gkModuleCusp K n).σ k φ) =
      archRepT μ (k : archGroup K n) (cuspVecL μ φ) := by sorry
