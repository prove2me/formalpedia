-- Prove2me | Theorems.hex_5e.hex_95.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_setIntegral_finset_biUnion_ae_e12acbba9870
-- name    : P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_setIntegral_finset_biUnion_ae_e12acbba9870
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:57:53.033501+00:00
-- url     : https://prove2.me/theorems/5e959f64-ed05-4f65-8d57-d5e2fef01aa7
-- title:
--   P2 M Ground Theory Heights  Heights Cone Integral Components set Integral finset bi Union ae e12acbba9870: P2 M Ground Theory Heights  Heights Cone Integral Components set Integral finset bi Union ae
-- statement:
--   The P2 M Ground Theory Heights  Heights Cone Integral Components set Integral finset bi Union ae e12acbba9870 construction uses the P2 M Ground Theory Heights  Heights Cone Integral Components set Integral finset bi Union ae e12acbba9870 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralComponents.lean#L61-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralComponents.lean#L61-L80

import Mathlib
import Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
import Definitions.hex_2e.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeMeetNull
import Definitions.hex_38.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConePtsIntegral
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_95.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open GroundTheory.Heights₂.Heights.ConeIntegralComponents
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_setIntegral_finset_biUnion_ae_e12acbba9870 {ι X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (t : Finset ι) {s : ι → Set X} (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → μ (s i ∩ s j) = 0) (hf : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, f x ∂μ = ∑ i ∈ t, ∫ x in s i, f x ∂μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ConeIntegralComponents».«setIntegral_finset_biUnion_ae» := P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_setIntegral_finset_biUnion_ae_e12acbba9870
