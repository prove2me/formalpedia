-- Prove2me | Theorems.hex_84.hex_de.Thm_P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_full_653807377711
-- name    : P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_full_653807377711
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:16:37.946902+00:00
-- url     : https://prove2.me/theorems/84de3e3d-6163-58c3-aff5-3bf7aebe605f
-- title:
--   P2 M Ground Theory Heights  Heights Chart Frac Separable hypotheses inhabited full 653807377711: P2 M Ground Theory Heights  Heights Chart Frac Separable hypotheses inhabited full 653807377711
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Frac Separable hypotheses inhabited full 653807377711 construction uses the P2 M Ground Theory Heights  Heights Chart Frac Separable hypotheses inhabited full 653807377711 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/InhabitedChartFracSeparable.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/InhabitedChartFracSeparable.lean#L51-L59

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
open ChartFracSeparableInhabited

theorem P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_full_653807377711 (F : Type) [Field F] [PerfectField F]
    (p : Ideal (MvPolynomial (Fin 1 × Fin 2) F)) [p.IsPrime] :
    IsProjPrime (⊥ : Ideal (MvPolynomial (Fin 2) F)) ∧
      IsChowForm (⊥ : Ideal (MvPolynomial (Fin 2) F)) (1 + 1) (D2 : MvPolynomial (Fin (1 + 1) × Fin 2) F) ∧
      linForm (coeffX1 F) ∉ (⊥ : Ideal (MvPolynomial (Fin 2) F)) ∧
      IsDomain (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p) ∧
      Function.Injective (algebraMap (Localization.AtPrime p)
        (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartFracSeparable».«hypotheses_inhabited_full» := P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_full_653807377711
