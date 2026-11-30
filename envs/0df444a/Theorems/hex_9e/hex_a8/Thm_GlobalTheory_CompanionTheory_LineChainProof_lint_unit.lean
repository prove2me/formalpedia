-- Prove2me | Theorems.hex_9e.hex_a8.Thm_GlobalTheory_CompanionTheory_LineChainProof_lint_unit
-- name    : GlobalTheory.CompanionTheory.LineChainProof.lint_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:10.152175+00:00
-- url     : https://prove2.me/theorems/9ea816ee-5e7e-5045-8d03-ada38cde7c51
-- title:
--   Line Chain Proof: lint unit
-- statement:
--   The Line Chain Proof construction uses the lint unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L367-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L367-L373

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof

theorem GlobalTheory.CompanionTheory.LineChainProof.lint_unit {u : ℝ → ℂ} (hu : Continuous u) :
    ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2) = ∫⁻ t in Ioc (0 : ℝ) 1, ‖u t‖ₑ ^ 2 := by sorry
