-- Prove2me | Theorems.hex_58.hex_34.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_finite_expansion_holds
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.finite_expansion_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:26:27.995191+00:00
-- url     : https://prove2.me/theorems/5834bf0a-2459-5a2b-9284-8e8fff8d2b30
-- title:
--   Fourier Expansion Eisenstein: finite expansion holds
-- statement:
--   The Fourier Expansion Eisenstein construction uses the finite expansion holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/MixedFourierArchSchwartz.lean#L126-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/MixedFourierArchSchwartz.lean#L126-L142

import Definitions.hex_39.hex_13.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasTemperateGrowthArchPoly
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_d1.hex_29.Def_GroundTheory_GlobalFields_TateThesis_Conductor
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_8b.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_MixedFourierArchSchwartz
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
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
open scoped Matrix nonZeroDivisors
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
open UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L1

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.finite_expansion_holds : SFin := by sorry
