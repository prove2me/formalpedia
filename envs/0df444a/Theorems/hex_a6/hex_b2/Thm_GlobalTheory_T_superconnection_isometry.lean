-- Prove2me | Theorems.hex_a6.hex_b2.Thm_GlobalTheory_T_superconnection_isometry
-- name    : GlobalTheory.T.superconnection_isometry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:38:03.21853+00:00
-- url     : https://prove2.me/theorems/a6b23bda-adb1-4e17-9383-d449b9a89e06
-- title:
--   T: superconnection isometry
-- statement:
--   The T construction uses the superconnection isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometryStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometryStatement.lean#L8-L9

import Mathlib
import Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometry
import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometryStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.superconnection_isometry : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g n : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h h' : Pt E g → ℝ) (φ : Pt E g → ℂ) (β : Fin n → E) (u : ℝ) (s : Pt E g → Ext (n + n + g)) (P : Pt E g), IsOpen B → P ∈ cov B g → DifferentiableOn ℂ φ (cov B g) → (∀ Q ∈ cov B g, φ Q ≠ 0) → (∀ Q ∈ cov B g, 0 < h Q) → DifferentiableAt ℝ h P → IsIsometry B h h' φ → DifferentiableAt ℝ s P → superconn τ h' β u (fun Q => φ Q • s Q) P = φ P • superconn τ h β u s P := by sorry
