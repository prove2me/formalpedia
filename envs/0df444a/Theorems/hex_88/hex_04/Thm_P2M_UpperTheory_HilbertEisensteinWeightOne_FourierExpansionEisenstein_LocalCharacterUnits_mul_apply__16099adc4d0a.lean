-- Prove2me | Theorems.hex_88.hex_04.Thm_P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalCharacterUnits_mul_apply__16099adc4d0a
-- name    : P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalCharacterUnits_mul_apply__16099adc4d0a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T17:48:49.683928+00:00
-- url     : https://prove2.me/theorems/880477ca-480e-5df0-b8e1-fd881e3047e7
-- title:
--   P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein Local Character Units mul apply  16099adc4d0a: P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein
-- statement:
--   The P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein Local Character Units mul apply  16099adc4d0a construction uses the P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein Local Character Units mul apply  16099adc4d0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CharacterProductHolds.lean#L90-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CharacterProductHolds.lean#L90-L90

import Definitions.hex_72.hex_75.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HcToIdele
import Definitions.hex_0b.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CharacterProductHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_8d.hex_e9.Thm_P2M_GlobalTheory_CMVal_IdealIdele_mul_apply__adcf02adb2ae
import Theorems.hex_7c.hex_7f.Thm_P2M_GlobalTheory_OrbitGrowth_mul_apply__1ef562d11778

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
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published GroundTheory.LocalField
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalCharacterUnits
open L4 GroundTheory.Automorphic.GodementSection
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalCharacterUnits_mul_apply__16099adc4d0a (x y : Af F) (w : HeightOneSpectrum (𝓞 F)) : (x * y) w = x w * y w := by sorry

alias «UpperTheory».«HilbertEisensteinWeightOne».«FourierExpansionEisenstein».«LocalCharacterUnits».«mul_apply'» := P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalCharacterUnits_mul_apply__16099adc4d0a
