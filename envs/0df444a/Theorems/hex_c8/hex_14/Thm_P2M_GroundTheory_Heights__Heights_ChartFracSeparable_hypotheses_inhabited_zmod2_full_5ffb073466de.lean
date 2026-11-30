-- Prove2me | Theorems.hex_c8.hex_14.Thm_P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_zmod2_full_5ffb073466de
-- name    : P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_zmod2_full_5ffb073466de
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:49.217279+00:00
-- url     : https://prove2.me/theorems/c8146583-be1c-5dbb-ab0f-7fd0c3db5e80
-- title:
--   P2 M Ground Theory Heights  Heights Chart Frac Separable hypotheses inhabited zmod2 full 5ffb073466de: P2 M Ground Theory Heights  Heights Chart Frac Separable hypotheses inhabited zmod2 full 5ffb0734
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Frac Separable hypotheses inhabited zmod2 full 5ffb073466de construction uses the P2 M Ground Theory Heights  Heights Chart Frac Separable hypotheses inhabited zmod2 full 5ffb073466de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/InhabitedChartFracSeparable.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/InhabitedChartFracSeparable.lean#L79-L87

import Mathlib
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_00.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PIncIdealBelow
import Definitions.hex_1a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartLocDomain
import Definitions.hex_ad.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartKernel
import Definitions.hex_80.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartIncDomain
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartNormSep
import Definitions.hex_a2.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_InhabitedChartFracSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial LineChowForm SectionLine
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_zmod2_full_5ffb073466de :
    IsProjPrime (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))) ∧
      IsChowForm (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))) (1 + 1)
        (D2 : MvPolynomial (Fin (1 + 1) × Fin 2) (ZMod 2)) ∧
      linForm (coeffX1 (ZMod 2)) ∉ (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))) ∧
      IsDomain (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))) (coeffX1 (ZMod 2)) 1 ⊥) ∧
      Function.Injective (algebraMap (Localization.AtPrime (⊥ : Ideal (MvPolynomial (Fin 1 × Fin 2) (ZMod 2))))
        (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))) (coeffX1 (ZMod 2)) 1 ⊥)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartFracSeparable».«hypotheses_inhabited_zmod2_full» := P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_zmod2_full_5ffb073466de
