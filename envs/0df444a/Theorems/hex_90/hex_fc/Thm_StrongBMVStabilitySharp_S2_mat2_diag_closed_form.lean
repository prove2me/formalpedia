-- Prove2me | Theorems.hex_90.hex_fc.Thm_StrongBMVStabilitySharp_S2_mat2_diag_closed_form
-- name    : StrongBMVStabilitySharp.S2_mat2_diag_closed_form
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:42:19.796519+00:00
-- url     : https://prove2.me/theorems/90fc7c94-c6d3-5aac-ac8a-60301ce6e33c
-- title:
--   S2 mat2 diag closed form: Inductive ALL-m >= 2 2x2 matrix word-sum closed form for S_{m, 2}(diag(1, r), sym(b1, b12, b2))
-- statement:
--   Inductive ALL-m >= 2 2x2 matrix word-sum closed form for S_{m, 2}(diag(1, r), sym(b1, b12, b2))
--       with ARBITRARY diagonals b1, b2 and off-diagonal b12 (Theorem 5.1(i)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrongBMVStabilitySharp.S2_mat2_diag_closed_form` from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L866-L1089

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.S2_mat2_diag_closed_form (m : Nat) (hm : m ≥ 2) (r b1 b12 b2 : Int) :
    S2_mat2 m (Mat2.diag 1 r) (Mat2.sym b1 b12 b2) =
      ⟨triM m * (b1 * b1) + (b12 * b12) * polyP m r,
       b12 * (b1 * polyP m r + b2 * polyQ m r),
       b12 * (b1 * polyP m r + b2 * polyQ m r),
       triM m * (b2 * b2) * (r ^ (m - 2)) + (b12 * b12) * polyQ m r⟩ := by sorry
