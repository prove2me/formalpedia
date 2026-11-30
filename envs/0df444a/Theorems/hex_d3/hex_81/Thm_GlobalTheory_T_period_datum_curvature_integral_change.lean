-- Prove2me | Theorems.hex_d3.hex_81.Thm_GlobalTheory_T_period_datum_curvature_integral_change
-- name    : GlobalTheory.T.period_datum_curvature_integral_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T23:05:32.968454+00:00
-- url     : https://prove2.me/theorems/d38120e3-b9cb-5334-a9ab-d46fd633a13f
-- title:
--   T: period datum curvature integral change
-- statement:
--   The T construction uses the period datum curvature integral change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodDatumCurvatureIntegralChangeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodDatumCurvatureIntegralChangeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChange
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_b2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.period_datum_curvature_integral_change : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (M : Submodule ℤ (Fl g)) (γ : Sp g) (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (b : E) (u : ℝ) (D : Set (Fl g)) (K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext (n + n + g) →L[ℂ] Ext (n + n + g)), IsPeriodMap B τ → IsDatum B (fun b => moeb γ (τ b)) (latAct M γ) j h → b ∈ B → IsHeatKernel (fun b => moeb γ (τ b)) (latAct M γ) j h β b u D K → IsHeatKernel τ M (fun l P => j (l ᵥ* (γ⁻¹).mat) (reframe τ γ P)) (fun P => h (reframe τ γ P)) β b u ((fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D) (kerConj n (den γ (τ b)) K) := by sorry
