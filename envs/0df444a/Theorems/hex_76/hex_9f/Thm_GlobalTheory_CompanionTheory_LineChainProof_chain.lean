-- Prove2me | Theorems.hex_76.hex_9f.Thm_GlobalTheory_CompanionTheory_LineChainProof_chain
-- name    : GlobalTheory.CompanionTheory.LineChainProof.chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:24.504331+00:00
-- url     : https://prove2.me/theorems/769f1908-cc68-508d-afaa-3b54755e6766
-- title:
--   Line Chain Proof: chain
-- statement:
--   The Line Chain Proof construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L300-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L300-L346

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

theorem GlobalTheory.CompanionTheory.LineChainProof.chain (m : ℕ) (z : Fin m → ℂ) (R : ℝ) (hz : ∀ k, (z k).re + R ≠ 0) : ∃ C : ℝ, 0 < C ∧
    ∀ F : Fin (m + 1) → ℝ → ℂ,
      (∀ (k : Fin m) (t : ℝ), 0 ≤ t →
        HasDerivAt (F k.succ) (z k * F k.succ t + F k.castSucc t) t) →
      (∀ k, Continuous (F k)) →
      (∀ k, IntegrableOn (wt R (F k)) (Ioi 0)) →
      ∫ t in Ioi (0 : ℝ), wt R (F (Fin.last m)) t ≤
        C * ((∑ k, ∫ t in Ioc (0 : ℝ) 1, ‖F k t‖ ^ 2) + ∫ t in Ioi (0 : ℝ), wt R (F 0) t) := by sorry
