-- Prove2me | Theorems.hex_ce.hex_bc.Thm_GlobalTheory_TorsionForm_Gauge_curv_reframe_conj
-- name    : GlobalTheory.TorsionForm.Gauge.curv_reframe_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:38:47.115638+00:00
-- url     : https://prove2.me/theorems/cebc48f1-ab36-5752-90e2-0e518e7fdc67
-- title:
--   Gauge: curv reframe conj
-- statement:
--   The Gauge construction uses the curv reframe conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureReframedMetricEq.lean#L33-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureReframedMetricEq.lean#L33-L67

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_f6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompatStatement
import Definitions.hex_37.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarGaugeReframeCompatStatement
import Definitions.hex_7a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompatStatement
import Definitions.hex_2b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreementStatement
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnOfPeriodStatement
import Definitions.hex_0d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframeStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_89.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureReframedMetricEq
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge

theorem GlobalTheory.TorsionForm.Gauge.curv_reframe_conj {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (h : Pt E g → ℝ)
    (β : Fin n → E) (b : E) (u : ℝ) (f : (Fin g → ℂ) → Ext (n + n + g))
    (hτ : IsPeriodMap B τ) (hτ' : IsPeriodMap B (fun b => moeb γ (τ b)))
    (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P) (hb : b ∈ B)
    (hf : ContDiff ℝ ∞ f) (z : Fin g → ℂ) :
    curv τ (fun P => h (reframe τ γ P)) β b u
        (fun y => frameMap n (den γ (τ b)) (f (y ᵥ* (den γ (τ b))⁻¹))) z =
      frameMap n (den γ (τ b)) (curv (fun b => moeb γ (τ b)) h β b u f (z ᵥ* (den γ (τ b))⁻¹)) := by sorry
