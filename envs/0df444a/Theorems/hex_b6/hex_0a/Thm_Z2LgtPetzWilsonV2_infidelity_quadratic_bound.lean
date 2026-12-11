-- Prove2me | Theorems.hex_b6.hex_0a.Thm_Z2LgtPetzWilsonV2_infidelity_quadratic_bound
-- name    : Z2LgtPetzWilsonV2.infidelity_quadratic_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:20:53.734592+00:00
-- url     : https://prove2.me/theorems/b60abf81-7dba-5efc-b58b-6fea22e2a76a
-- title:
--   Infidelity quadratic bound: T15: Scaled-integer infidelity bound 0 <= S^2 - F^2 <= 2 S (S - F) for 0 <= F <= S
-- statement:
--   T15: Scaled-integer infidelity bound 0 <= S^2 - F^2 <= 2 S (S - F) for 0 <= F <= S.
--       With S = 1 (unit scale), this is 0 <= E_rec = 1 - F^2 <= 2(1 - F).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.infidelity_quadratic_bound` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L307-L326

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.infidelity_quadratic_bound (F S : Int) (h0 : 0 ≤ F) (hFS : F ≤ S) :
    0 ≤ S * S - F * F ∧ S * S - F * F ≤ 2 * S * (S - F) := by sorry
