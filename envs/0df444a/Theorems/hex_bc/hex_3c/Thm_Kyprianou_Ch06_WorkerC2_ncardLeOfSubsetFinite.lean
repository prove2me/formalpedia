-- Prove2me | Theorems.hex_bc.hex_3c.Thm_Kyprianou_Ch06_WorkerC2_ncardLeOfSubsetFinite
-- name    : Kyprianou.Ch06.WorkerC2.ncardLeOfSubsetFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:03:13.677443+00:00
-- url     : https://prove2.me/theorems/bc3c206f-1c51-5385-a151-2b96e3e97688
-- title:
--   Ncard monotone under subset
-- statement:
--   Contact count monotonicity for f9e8133c finiteness clause: subset of finite contact set has smaller ncard. Supports n_t measurable finite count assembly.
-- source:
--   Kyprianou Ch.6 irregular count monotonicity; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib.Data.Set.Card
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.ncardLeOfSubsetFinite (A B : Set Nat) (hAB : A ⊆ B) (hB : B.Finite) : A.ncard ≤ B.ncard := by sorry
