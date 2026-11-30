-- Prove2me | Theorems.hex_bb.hex_b4.Thm_GlobalTheory_T_connection_pullback_differentiable
-- name    : GlobalTheory.T.connection_pullback_differentiable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:17:37.815872+00:00
-- url     : https://prove2.me/theorems/bbb4badd-a540-483c-8d4d-5fa603037172
-- title:
--   T: connection pullback differentiable
-- statement:
--   The T construction uses the connection pullback differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionPullbackDifferentiableStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionPullbackDifferentiableStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiable
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.connection_pullback_differentiable : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {g n : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (φ : E' → E) (β : Fin n → E') (u : ℝ) (s : Pt E g → Ext (n + n + g)) (P : Pt E' g), DifferentiableAt ℂ φ P.1 → (∀ i j, DifferentiableAt ℂ (fun b => τ b i j) (φ P.1)) → DifferentiableAt ℝ h (φ P.1, P.2) → h (φ P.1, P.2) ≠ 0 → DifferentiableAt ℝ s (φ P.1, P.2) → superconn (τ ∘ φ) (fun Q => h (φ Q.1, Q.2)) β u (fun Q => s (φ Q.1, Q.2)) P = superconn τ h (fun i => fderiv ℂ φ P.1 (β i)) u s (φ P.1, P.2) := by sorry
