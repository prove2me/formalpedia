-- Prove2me | Theorems.hex_88.hex_5a.Thm_UpperTheory_HilbertEisensteinWeightOne_eisensteinGrowth_inv_mul_rpow_half_le
-- name    : UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth.inv_mul_rpow_half_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:19:51.051933+00:00
-- url     : https://prove2.me/theorems/885a72ea-ca51-5cd2-9314-ca58ebc8f133
-- title:
--   eisenstein Growth: inv mul rpow half le
-- statement:
--   The eisenstein Growth construction uses the inv mul rpow half le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/SGrowth.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/SGrowth.lean#L30-L35

import Definitions.hex_f4.hex_27.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_EisensteinGrowth
import Definitions.hex_a8.hex_1b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SGrowth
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
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth.inv_mul_rpow_half_le (x : ℝ) (hx : 0 < x) : x⁻¹ * x ^ ((1 : ℝ) / 2) ≤ 1 + x⁻¹ := by sorry
