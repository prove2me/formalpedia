-- Prove2me | Theorems.hex_6d.hex_0c.Thm_GroundTheory_Automorphic_UnitaryAdmissible_cuspRep_integrated_eq_smul
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.cuspRep_integrated_eq_smul
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:10.309972+00:00
-- url     : https://prove2.me/theorems/6d0c918d-7c7b-5a4b-80ff-dbb0e808b569
-- title:
--   Unitary Admissible: cusp Rep integrated eq smul
-- statement:
--   The Unitary Admissible construction uses the cusp Rep integrated eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspFinite.lean#L48-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspFinite.lean#L48-L87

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

theorem GroundTheory.Automorphic.UnitaryAdmissible.cuspRep_integrated_eq_smul (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (F : CompactlySupportedContinuousMap (normOneGL K n) ℂ) (c : ℂ) (φ : cuspForms K n)
    (hΘ : ∀ y : normOneGL K n,
      ∫ x, F x * (φ : AdelicGLn.AdelicGL K n → ℂ) ((y : AdelicGLn.AdelicGL K n) * x) ∂μ =
        c * (φ : AdelicGLn.AdelicGL K n → ℂ) y) :
    (cuspRep μ).integrated μ (UnitaryRep.ccToL1 μ F) (cuspToL2 μ φ) = c • cuspToL2 μ φ := by sorry
