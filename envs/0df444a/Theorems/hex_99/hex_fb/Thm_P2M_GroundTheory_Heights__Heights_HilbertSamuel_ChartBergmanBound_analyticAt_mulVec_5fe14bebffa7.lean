-- Prove2me | Theorems.hex_99.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_analyticAt_mulVec_5fe14bebffa7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_analyticAt_mulVec_5fe14bebffa7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:44.02805+00:00
-- url     : https://prove2.me/theorems/99fb86eb-de25-5771-9141-22f47f446c75
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound analytic At mul Vec 5fe14bebffa7: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound analytic At mul Vec 5fe1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound analytic At mul Vec 5fe14bebffa7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound analytic At mul Vec 5fe14bebffa7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartBergmanBound.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartBergmanBound.lean#L67-L69

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_4b.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartBergman
import Definitions.hex_9a.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexTaylor
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_05.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartBergmanBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Asymptotics ReciprocityTheory.AnForm Matrix
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartBergmanBound

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_analyticAt_mulVec_5fe14bebffa7 {D : ℕ} (N : Matrix (Fin D) (Fin D) ℂ) (w : Fin D → ℂ) :
    AnalyticAt ℂ (fun w : Fin D → ℂ => N *ᵥ w) w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartBergmanBound».«analyticAt_mulVec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_analyticAt_mulVec_5fe14bebffa7
