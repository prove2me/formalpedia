-- Prove2me | Theorems.hex_7e.hex_cd.Thm_GlobalTheory_TorsionForm_Gauge_superconn_smul
-- name    : GlobalTheory.TorsionForm.Gauge.superconn_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:34:50.944768+00:00
-- url     : https://prove2.me/theorems/7ecdadcc-bddd-425e-a55b-c4b73b6dc873
-- title:
--   Gauge: superconn smul
-- statement:
--   The Gauge construction uses the superconn smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionSmul.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionSmul.lean#L75-L82

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.superconn_smul (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g n : ℕ)
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (ρ : Pt E g → ℂ) (s : Pt E g → Ext (n + n + g)) (P : Pt E g) :
    DifferentiableAt ℝ ρ P → DifferentiableAt ℝ s P →
      superconn τ h β u (fun Q => ρ Q • s Q) P = ρ P • superconn τ h β u s P + commOp τ β u ρ P (s P) := by sorry
