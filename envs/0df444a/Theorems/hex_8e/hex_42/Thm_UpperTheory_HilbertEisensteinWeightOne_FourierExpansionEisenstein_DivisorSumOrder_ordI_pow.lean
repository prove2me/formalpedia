-- Prove2me | Theorems.hex_8e.hex_42.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_DivisorSumOrder_ordI_pow
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.DivisorSumOrder.ordI_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T15:49:49.464484+00:00
-- url     : https://prove2.me/theorems/8e425f87-11b3-56c0-a2a4-225f23900d6b
-- title:
--   Divisor Sum Order: ord I pow
-- statement:
--   The Divisor Sum Order construction uses the ord I pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CoefficientDivisorHolds.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CoefficientDivisorHolds.lean#L26-L34

import Definitions.hex_3e.hex_cf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchInt
import Definitions.hex_49.hex_9f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibFresh
import Definitions.hex_f5.hex_8c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CoefficientDivisorHolds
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
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.DivisorSumOrder
variable {F : Type} [Field F] [NumberField F]
open Classical

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.DivisorSumOrder.ordI_pow (v w : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    ordI v (w.asIdeal ^ k) = if v = w then k else 0 := by sorry
