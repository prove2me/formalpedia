-- Prove2me | Theorems.hex_4b.hex_b8.Thm_LexTensorStrongSNFCore_turan_lap_mult_sum
-- name    : LexTensorStrongSNFCore.turan_lap_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:58:48.112875+00:00
-- url     : https://prove2.me/theorems/4bb8db41-a30c-5cce-b594-7ddf3cfa48b4
-- title:
--   Turan lap mult sum: Turan L(K_a[E_m]) total invariant-factor multiplicity balance for a >= 2, m >= 2:
-- statement:
--   Turan L(K_a[E_m]) total invariant-factor multiplicity balance for a >= 2, m >= 2:
--       (a - 1) + 1 + a * (m - 2) + 1 + (a - 2) + 1 = a * m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.turan_lap_mult_sum` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L104-L111

theorem LexTensorStrongSNFCore.turan_lap_mult_sum (a m : Nat) (ha : 2 <= a) (hm : 2 <= m) :
    (a - 1) + 1 + a * (m - 2) + 1 + (a - 2) + 1 = a * m := by sorry
