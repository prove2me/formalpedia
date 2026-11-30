-- Prove2me | Theorems.hex_d7.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_det_smul_re_344f7eb9f561
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_det_smul_re_344f7eb9f561
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:19:00.302626+00:00
-- url     : https://prove2.me/theorems/d7e7968b-8fda-55dd-8917-1b5674973ef7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound det smul re 344f7eb9f561: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound det smul re 344f7eb9f561
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound det smul re 344f7eb9f561 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Bergman Bound det smul re 344f7eb9f561 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartBergmanBound.lean#L123-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartBergmanBound.lean#L123-L131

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_det_smul_re_344f7eb9f561 {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} {lam : Fin D → ℝ}
    (hdet : H.det = ∏ j, (lam j : ℂ)) :
    ((((1 / Real.pi : ℝ) : ℂ) • H).det).re = ∏ j, lam j / Real.pi := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartBergmanBound».«det_smul_re» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_det_smul_re_344f7eb9f561
