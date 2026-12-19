-- Prove2me | Theorems.hex_a2.hex_c8.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_exists_pureTensor_spherical
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.exists_pureTensor_spherical
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:29:49.296467+00:00
-- url     : https://prove2.me/theorems/a2c844f6-c7c3-5661-801d-df79957e9518
-- title:
--   GJStandard LCuspidal: exists pure Tensor spherical
-- statement:
--   The GJStandard LCuspidal construction uses the exists pure Tensor spherical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L688-L715
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L688-L715

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum AdelicGLn GLnLocal RestrictedTensor
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open scoped Classical

theorem GroundTheory.Automorphic.GJStandardLCuspidal.exists_pureTensor_spherical (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule) :
    ∃ (a : D.toDecomposition.W₁) (x : ∀ v, D.finite.W v), IsRestricted D.finite.ξ x ∧ a ≠ 0 ∧ (∀ v, x v ≠ 0) ∧
      ∀ v, fixedVectors (D.finite.π v) (integralGL (v.adicCompletion K) n) ≠ ⊥ →
        x v ∈ fixedVectors (D.finite.π v) (integralGL (v.adicCompletion K) n) := by sorry
