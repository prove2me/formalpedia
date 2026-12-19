-- Prove2me | Theorems.hex_8f.hex_d4.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_fderiv_mul_comp_integral
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.fderiv_mul_comp_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T16:48:38.274821+00:00
-- url     : https://prove2.me/theorems/8fd47f7b-f3bf-5740-a700-14502f96ae63
-- title:
--   Eisenstein Smoothness: fderiv mul comp integral
-- statement:
--   The Eisenstein Smoothness construction uses the fderiv mul comp integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LibSmoothDec.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LibSmoothDec.lean#L35-L61

import Definitions.hex_36.hex_76.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContDiffOnOfContDiffAtOne
import Definitions.hex_9e.hex_b5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibSmoothDec
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix SchwartzMap ContDiff Topology
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.fderiv_mul_comp_integral {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : P → E → ℂ} {h' : P → E →L[ℝ] ℂ} {z0 : E}
    (hh : ∀ᵐ p ∂μ, HasFDerivAt (h p) (h' p) z0) (hi1 : Integrable h' μ)
    (hi0 : Integrable (fun p => h p z0) μ)
    {H : E → ℂ} (HI : HasFDerivAt H (∫ p, h' p ∂μ) z0) (hH0 : H z0 = ∫ p, h p z0 ∂μ)
    {a : E → ℂ} {a' : E →L[ℝ] ℂ} {b : E → E} {b' : E →L[ℝ] E} {x0 : E}
    (ha : HasFDerivAt a a' x0) (hb : HasFDerivAt b b' x0) (hb0 : b x0 = z0) (X : E) :
    Integrable (fun p => fderiv ℝ (fun x => a x * h p (b x)) x0 X) μ ∧
      DifferentiableAt ℝ (fun x => a x * H (b x)) x0 ∧
      fderiv ℝ (fun x => a x * H (b x)) x0 X = ∫ p, fderiv ℝ (fun x => a x * h p (b x)) x0 X ∂μ := by sorry
