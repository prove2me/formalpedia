-- Prove2me | Theorems.hex_d0.hex_d9.Thm_GlobalTheory_T_trace_product_submatrix_norm_bound
-- name    : GlobalTheory.T.trace_product_submatrix_norm_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:47.830674+00:00
-- url     : https://prove2.me/theorems/d0d9f7d7-1269-5be9-ae40-0c6362d7d7ff
-- title:
--   T: trace product submatrix norm bound
-- statement:
--   The T construction uses the trace product submatrix norm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceProductSubmatrixNormBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceProductSubmatrixNormBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_28.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSubmatrixNormBound
import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_03.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSubmatrixNormBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trace_product_submatrix_norm_bound : ∀ {m : ℕ} (k : Fin (m + 1)) (P : Matrix (Fin k) (Fin k) ℂ) (X : Matrix (Fin m) (Fin m) ℂ) (b g : ℝ), 0 ≤ b → 0 ≤ g → (∀ y, ‖P *ᵥ y‖ ≤ b * ‖y‖) → (∀ x, ‖X *ᵥ x‖ ≤ g * ‖x‖) → ‖(P * X.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt)) (Fin.castLE (Nat.le_of_lt_succ k.isLt))).trace‖ ≤ m * (b * g) := by sorry
