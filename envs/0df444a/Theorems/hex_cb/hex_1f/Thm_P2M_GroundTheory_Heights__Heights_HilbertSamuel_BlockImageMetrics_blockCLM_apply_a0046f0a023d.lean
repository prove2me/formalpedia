-- Prove2me | Theorems.hex_cb.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_blockCLM_apply_a0046f0a023d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_blockCLM_apply_a0046f0a023d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:19:51.681389+00:00
-- url     : https://prove2.me/theorems/cb1fb8fb-e81e-5506-87b2-a042fe348275
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics block CLM apply a0046f0a023d: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics block CLM apply a0046f0a023d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics block CLM apply a0046f0a023d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics block CLM apply a0046f0a023d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageMetrics.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageMetrics.lean#L66-L67

import Mathlib
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_dd.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageMetrics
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageMetrics

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_blockCLM_apply_a0046f0a023d {K : Type} {ι : K → Type} (k₀ : K) (z : (Σ k, ι k) → ℂ) :
    blockCLM k₀ z = fun i => z ⟨k₀, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageMetrics».«blockCLM_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_blockCLM_apply_a0046f0a023d
