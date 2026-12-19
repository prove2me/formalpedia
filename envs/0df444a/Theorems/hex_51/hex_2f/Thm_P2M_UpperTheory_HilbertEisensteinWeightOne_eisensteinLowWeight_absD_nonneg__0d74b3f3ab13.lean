-- Prove2me | Theorems.hex_51.hex_2f.Thm_P2M_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_absD_nonneg__0d74b3f3ab13
-- name    : P2M_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_absD_nonneg__0d74b3f3ab13
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:39:54.885371+00:00
-- url     : https://prove2.me/theorems/512f0c83-b4dd-51b8-96bd-55d02e334048
-- title:
--   P2 M Upper Theory Hilbert Eisenstein Weight One eisenstein Low Weight abs D nonneg  0d74b3f3ab13: P2 M Upper Theory Hilbert Eisenstein Weight One eisenstein Low Weight abs D nonneg  0d74b3f3ab13
-- statement:
--   The P2 M Upper Theory Hilbert Eisenstein Weight One eisenstein Low Weight abs D nonneg  0d74b3f3ab13 construction uses the P2 M Upper Theory Hilbert Eisenstein Weight One eisenstein Low Weight abs D nonneg  0d74b3f3ab13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinLowWeight.lean#L448-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinLowWeight.lean#L448-L448

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_44.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CentralCharacterHolds
import Definitions.hex_49.hex_9f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibFresh
import Definitions.hex_37.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ChartEisIntDifferentiableAt
import Definitions.hex_b6.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_EisensteinLowWeight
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
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.eisensteinLowWeight
open Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem P2M_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_absD_nonneg__0d74b3f3ab13 (g : GA F 2) : 0 ≤ absD g := by sorry

alias «UpperTheory».«HilbertEisensteinWeightOne».«eisensteinLowWeight».«absD_nonneg'» := P2M_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_absD_nonneg__0d74b3f3ab13
