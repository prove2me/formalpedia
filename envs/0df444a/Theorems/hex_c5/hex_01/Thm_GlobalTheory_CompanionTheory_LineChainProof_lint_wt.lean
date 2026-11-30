-- Prove2me | Theorems.hex_c5.hex_01.Thm_GlobalTheory_CompanionTheory_LineChainProof_lint_wt
-- name    : GlobalTheory.CompanionTheory.LineChainProof.lint_wt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:10.165945+00:00
-- url     : https://prove2.me/theorems/c501cba4-e8cb-558e-a521-0fbf01d8f337
-- title:
--   Line Chain Proof: lint wt
-- statement:
--   The Line Chain Proof construction uses the lint wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L361-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L361-L365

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

theorem GlobalTheory.CompanionTheory.LineChainProof.lint_wt {S : ℝ} {u : ℝ → ℂ} (hi : IntegrableOn (wt S u) (Ioi 0)) :
    ∫⁻ t in Ioi (0 : ℝ), ‖u t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * S * t)) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), wt S u t) := by sorry
