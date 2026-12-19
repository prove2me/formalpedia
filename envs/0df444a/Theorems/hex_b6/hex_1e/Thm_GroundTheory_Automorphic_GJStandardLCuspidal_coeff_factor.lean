-- Prove2me | Theorems.hex_b6.hex_1e.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_coeff_factor
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.coeff_factor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:29:50.175719+00:00
-- url     : https://prove2.me/theorems/b61eee2f-70b1-5f3d-b613-70228a0b1207
-- title:
--   GJStandard LCuspidal: coeff factor
-- statement:
--   The GJStandard LCuspidal construction uses the coeff factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L545-L585
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L545-L585

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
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

theorem GroundTheory.Automorphic.GJStandardLCuspidal.coeff_factor (ω : ∀ v : HeightOneSpectrum (𝓞 K), GL (Fin n) (v.adicCompletion K) → ℂ)
    (hω : ∀ v y, ω v y * Fc P D a x hx μ 1 = Fc P D a x hx μ (Ev v y)) (ha : a ≠ 0) (hx0 : ∀ v, x v ≠ 0)
    (hF1 : Fc P D a x hx μ 1 ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K))) :
    ∀ g : AdelicGL K n, (∀ v ∉ T, D.finite.π v (GJStandardL.localComp n v g) (x v) = x v) →
      Fc P D a x hx μ g = Fc P D a x hx μ ((prodEquiv K n).symm (GJStandardL.archComp K n g, 1)) *
        ∏ v ∈ T, ω v (GJStandardL.localComp n v g) := by sorry
