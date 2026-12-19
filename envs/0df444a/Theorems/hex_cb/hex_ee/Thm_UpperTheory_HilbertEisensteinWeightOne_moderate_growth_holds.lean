-- Prove2me | Theorems.hex_cb.hex_ee.Thm_UpperTheory_HilbertEisensteinWeightOne_moderate_growth_holds
-- name    : UpperTheory.HilbertEisensteinWeightOne.moderate_growth_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:13:10.292362+00:00
-- url     : https://prove2.me/theorems/cbee3b13-22bd-51a8-be47-9c8e4dfe0e9f
-- title:
--   Hilbert Eisenstein Weight One: moderate growth holds
-- statement:
--   The Hilbert Eisenstein Weight One construction uses the moderate growth holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/SGrowth.lean#L54-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/SGrowth.lean#L54-L189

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
open UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth

theorem UpperTheory.HilbertEisensteinWeightOne.moderate_growth_holds : SPois → SInt → SSmooth → SGrowth := by sorry
