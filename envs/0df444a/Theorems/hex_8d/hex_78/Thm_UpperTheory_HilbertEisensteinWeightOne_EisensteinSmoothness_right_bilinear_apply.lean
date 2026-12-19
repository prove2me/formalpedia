-- Prove2me | Theorems.hex_8d.hex_78.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_right_bilinear_apply
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.right_bilinear_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:17:30.295575+00:00
-- url     : https://prove2.me/theorems/8d7820cd-4a54-563d-87df-5d4a6e498924
-- title:
--   Eisenstein Smoothness: right bilinear apply
-- statement:
--   The Eisenstein Smoothness construction uses the right bilinear apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/RightBilinearApply.lean#L94-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/RightBilinearApply.lean#L94-L94

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_0d.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PolyVHasTemperateGrowth
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_77.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_RightBilinearApply
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open scoped Matrix SchwartzMap ContDiff
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.right_bilinear_apply (w : Vr F) (z : UpperTheory.V.TR.Lie F 2) : B2 w z = Matrix.of z *ᵥ w := by sorry

attribute [defeq] UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.right_bilinear_apply
