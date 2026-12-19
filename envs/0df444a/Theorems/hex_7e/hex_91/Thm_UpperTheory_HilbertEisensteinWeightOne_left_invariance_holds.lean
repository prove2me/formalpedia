-- Prove2me | Theorems.hex_7e.hex_91.Thm_UpperTheory_HilbertEisensteinWeightOne_left_invariance_holds
-- name    : UpperTheory.HilbertEisensteinWeightOne.left_invariance_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:34:45.337186+00:00
-- url     : https://prove2.me/theorems/7e9124f0-25d1-52b7-a0c2-05b1681636ab
-- title:
--   Hilbert Eisenstein Weight One: left invariance holds
-- statement:
--   The Hilbert Eisenstein Weight One construction uses the left invariance holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LeftInvarianceHolds.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LeftInvarianceHolds.lean#L55-L58

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_b8.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LeftInvarianceHolds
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
open UpperTheory UpperTheory.HilbertEisensteinWeightOne

theorem UpperTheory.HilbertEisensteinWeightOne.left_invariance_holds : SPois → SInt → SSmooth → SLeft := by sorry
