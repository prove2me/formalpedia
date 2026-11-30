-- Prove2me | Theorems.hex_cf.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_sub_chiP_isBigO_b03658341f09
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_sub_chiP_isBigO_b03658341f09
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:36.873504+00:00
-- url     : https://prove2.me/theorems/cfddede8-35a3-510e-bc4f-39adeb6eaef3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective sub chi P is Big O b03658341f09: P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective sub chi P is Big
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective sub chi P is Big O b03658341f09 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective sub chi P is Big O b03658341f09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionToProjective.lean#L34-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionToProjective.lean#L34-L74

import Mathlib
import Definitions.hex_4f.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopPullFS
import Definitions.hex_80.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjDegGenDeg
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_12.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFrameChange
import Definitions.hex_be.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricToFS
import Definitions.hex_a6.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionToProjective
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ReductionToProjective

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_sub_chiP_isBigO_b03658341f09 (D k : ℕ) (δ C : ℝ) (hδ : 0 ≤ δ) (chi : ℕ → ℝ)
    (hlo : ∀ n : ℕ, k + 1 ≤ n → δ * chiP D (n - k) - C * (n : ℝ) ^ D * Real.log (n + 1) ≤ chi n)
    (hhi : ∀ n : ℕ, k + 1 ≤ n → chi n ≤ δ * chiP D (n + k) + C * (n : ℝ) ^ D * Real.log (n + 1)) :
    (fun n => chi n - δ * chiP D n) =O[atTop] fun n : ℕ => (n : ℝ) ^ D * Real.log ((n : ℝ) + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ReductionToProjective».«sub_chiP_isBigO» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_sub_chiP_isBigO_b03658341f09
