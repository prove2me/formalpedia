-- Prove2me | Theorems.hex_8a.hex_d7.Thm_GlobalTheory_CompanionTheory_LineChainProof_step
-- name    : GlobalTheory.CompanionTheory.LineChainProof.step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:10.572016+00:00
-- url     : https://prove2.me/theorems/8ad70f97-1c8b-540c-a258-44c49e4e63f7
-- title:
--   Line Chain Proof: step
-- statement:
--   The Line Chain Proof construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L251-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L251-L298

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

theorem GlobalTheory.CompanionTheory.LineChainProof.step {z : ℂ} {R : ℝ} (ha : z.re + R ≠ 0) : ∃ K : ℝ, 0 < K ∧
    ∀ u g : ℝ → ℂ, Continuous u → Continuous g →
      (∀ t, 0 ≤ t → HasDerivAt u (z * u t + g t) t) →
      IntegrableOn (wt R u) (Ioi 0) → IntegrableOn (wt R g) (Ioi 0) →
      ∫ t in Ioi (0 : ℝ), wt R u t ≤
        K * ((∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2) + ∫ t in Ioi (0 : ℝ), wt R g t) := by sorry
