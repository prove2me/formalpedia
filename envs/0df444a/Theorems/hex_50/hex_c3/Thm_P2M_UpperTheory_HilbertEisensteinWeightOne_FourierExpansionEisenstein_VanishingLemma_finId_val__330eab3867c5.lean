-- Prove2me | Theorems.hex_50.hex_c3.Thm_P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_VanishingLemma_finId_val__330eab3867c5
-- name    : P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_VanishingLemma_finId_val__330eab3867c5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:16:46.972564+00:00
-- url     : https://prove2.me/theorems/50c3b0b3-67e1-5362-846b-046d7c4b74c8
-- title:
--   P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein Vanishing Lemma fin Id val  330eab3867c5: P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein Vani
-- statement:
--   The P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein Vanishing Lemma fin Id val  330eab3867c5 construction uses the P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein Vanishing Lemma fin Id val  330eab3867c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/KernelMeasureBoundAndMeasurability.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/KernelMeasureBoundAndMeasurability.lean#L16-L22

import Definitions.hex_60.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_P5meas
import Definitions.hex_a2.hex_62.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_UnitaryTransvectionZeroSecondMemClosure
import Definitions.hex_16.hex_f2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_KernelMeasureBoundAndMeasurability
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
open NumberField.mixedEmbedding WithZero
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.VanishingLemma
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_VanishingLemma_finId_val__330eab3867c5 (yf : (Af F)ˣ) : ((finId F yf : (Ad F)ˣ) : Ad F) = (1, (yf : Af F)) := by sorry

alias «UpperTheory».«HilbertEisensteinWeightOne».«FourierExpansionEisenstein».«VanishingLemma».«finId_val'» := P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_VanishingLemma_finId_val__330eab3867c5
