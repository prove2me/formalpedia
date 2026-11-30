-- Prove2me | Theorems.hex_6b.hex_f2.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_dbarAdj_gauge
-- name    : GlobalTheory.TorsionForm.Gauge.AdjConj.dbarAdj_gauge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:40.521082+00:00
-- url     : https://prove2.me/theorems/6bf2f572-8bb1-513b-9f06-51cb32729410
-- title:
--   Adj Conj: dbar Adj gauge
-- statement:
--   The Adj Conj construction uses the dbar Adj gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompat.lean#L136-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompat.lean#L136-L204

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContractionStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.AdjConj

theorem GlobalTheory.TorsionForm.Gauge.AdjConj.dbarAdj_gauge {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (h : Pt E g → ℝ)
    (s : Pt E g → Ext (n + n + g)) (hτ : IsPeriodMap B τ)
    (hτ' : IsPeriodMap B (fun b => moeb γ (τ b))) (hh : ContDiffOn ℝ ∞ h (cov B g))
    (hpos : ∀ P ∈ cov B g, 0 < h P) (hs : DifferentiableOn ℝ s (cov B g)) :
    ∀ P ∈ cov B g, dbarAdj τ (fun Q => h (reframe τ γ Q)) (gauge n τ γ s) P =
      frameAt n τ γ P.1 (dbarAdj (fun b => moeb γ (τ b)) h s (reframe τ γ P)) := by sorry
