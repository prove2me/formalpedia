-- Prove2me | Theorems.hex_d4.hex_34.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Bv_inv
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.Bv_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:29:32.69784+00:00
-- url     : https://prove2.me/theorems/d434a11f-bfa6-5995-99cb-9e8c896aaac5
-- title:
--   GJStandard LCuspidal: Bv inv
-- statement:
--   The GJStandard LCuspidal construction uses the Bv inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L439-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L439-L443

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
  (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule)
  (a : D.toDecomposition.W₁) (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x)
  (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GJStandardLCuspidal.Bv_inv (v : HeightOneSpectrum (𝓞 K)) (g : GL (Fin n) (v.adicCompletion K)) (u w : D.finite.W v) :
    inner ℂ (Bv P D a x hx μ v (D.finite.π v g u)) (Bv P D a x hx μ v (D.finite.π v g w)) =
      inner ℂ (Bv P D a x hx μ v u) (Bv P D a x hx μ v w) := by sorry
