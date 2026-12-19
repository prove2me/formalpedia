-- Prove2me | Theorems.hex_a0.hex_a0.Thm_P2M_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_low_identity__8f78d1635a9f
-- name    : P2M_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_low_identity__8f78d1635a9f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:36:39.242351+00:00
-- url     : https://prove2.me/theorems/a0a0b824-1de5-5bce-9a28-8b2e2af11908
-- title:
--   P2 M Upper Theory Hilbert Eisenstein Weight One eisenstein Low Weight low identity  8f78d1635a9f: P2 M Upper Theory Hilbert Eisenstein Weight One eisenstein Low Weight low identity  8f78d1635a9f
-- statement:
--   The P2 M Upper Theory Hilbert Eisenstein Weight One eisenstein Low Weight low identity  8f78d1635a9f construction uses the P2 M Upper Theory Hilbert Eisenstein Weight One eisenstein Low Weight low identity  8f78d1635a9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinLowWeight.lean#L224-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinLowWeight.lean#L224-L228

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_44.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CentralCharacterHolds
import Definitions.hex_49.hex_9f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibFresh
import Definitions.hex_37.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ChartEisIntDifferentiableAt
import Definitions.hex_b6.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_EisensteinLowWeight
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_46.hex_8c.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_fac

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
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.eisensteinLowWeight
open Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem P2M_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_low_identity__8f78d1635a9f (x y : ℝ) : DA x y - Complex.I * DB x y = DZ x y + fac x (-y) := by sorry

alias «UpperTheory».«HilbertEisensteinWeightOne».«eisensteinLowWeight».«low_identity'» := P2M_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_low_identity__8f78d1635a9f
