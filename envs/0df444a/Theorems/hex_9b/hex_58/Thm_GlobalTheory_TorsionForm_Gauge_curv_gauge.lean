-- Prove2me | Theorems.hex_9b.hex_58.Thm_GlobalTheory_TorsionForm_Gauge_curv_gauge
-- name    : GlobalTheory.TorsionForm.Gauge.curv_gauge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:46:23.907602+00:00
-- url     : https://prove2.me/theorems/9b582a82-f98a-5a40-8eb7-b0183ab886c6
-- title:
--   Gauge: curv gauge
-- statement:
--   The Gauge construction uses the curv gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnConstSmul.lean#L77-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnConstSmul.lean#L77-L121

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_5c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOnStatement
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometryStatement
import Definitions.hex_d2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmulStatement
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGaugeStatement
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnConstSmul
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
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm.Gauge
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.curv_gauge {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {h h' : Pt E g → ℝ}
    {φ : Pt E g → ℂ} (hτ : IsPeriodMap B τ) (hh : ContDiffOn ℝ ∞ h (cov B g))
    (hh0 : ∀ P ∈ cov B g, 0 < h P) (hh' : ContDiffOn ℝ ∞ h' (cov B g))
    (hh'0 : ∀ P ∈ cov B g, 0 < h' P) (hφ : DifferentiableOn ℂ φ (cov B g))
    (hφ0 : ∀ P ∈ cov B g, φ P ≠ 0) (hisom : IsIsometry B h h' φ) (β : Fin n → E) (u : ℝ) {b : E}
    (hb : b ∈ B) {f : (Fin g → ℂ) → Ext (n + n + g)} (hf : ContDiff ℝ ∞ f) (z : Fin g → ℂ) :
    curv τ h' β b u (fun y => φ (b, y) • f y) z = φ (b, z) • curv τ h β b u f z := by sorry
