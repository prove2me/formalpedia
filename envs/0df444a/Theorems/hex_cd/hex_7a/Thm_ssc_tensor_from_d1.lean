-- Prove2me | Theorems.hex_cd.hex_7a.Thm_ssc_tensor_from_d1
-- name    : ssc_tensor_from_d1
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:06.651795+00:00
-- url     : https://prove2.me/theorems/cd7a3ccf-b041-5c20-b85c-b551c7c96498
-- title:
--   Boolean network contraction from the general contraction theorem
-- statement:
--   The Boolean contraction theorem follows from the general contracting machine with its verified entry evaluator.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_b7.hex_c1.Def_SscContraction

open Ssc Ssc.D1

theorem ssc_tensor_from_d1 (a : ℕ)
    (backend : ∀ (b : ℕ), 0<b → ∀ {q : ℕ} (M : Machine q), Solver (a+1) 1 b (a+1) M) :
    TensorSolver a := by sorry
