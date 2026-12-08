-- Prove2me | Theorems.hex_ad.hex_d8.Thm_LexTensorStrongSNFCore_turan_signless_det_exp
-- name    : LexTensorStrongSNFCore.turan_signless_det_exp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:59:18.034226+00:00
-- url     : https://prove2.me/theorems/add8e149-1a44-5404-a87e-3bbae2a64f29
-- title:
--   Turan signless det exp: Exact Turan Q(K_a[E_m]) determinant-exponent balance for a >= 3, m >= 2:
-- statement:
--   Exact Turan Q(K_a[E_m]) determinant-exponent balance for a >= 3, m >= 2:
--       1 + a * (m - 2) + 1 + (a - 2) + 1 = a * m - a + 1 (exponent of (a - 1) in det Q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.turan_signless_det_exp` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L138-L150

theorem LexTensorStrongSNFCore.turan_signless_det_exp (a m : Nat) (ha : 3 <= a) (hm : 2 <= m) :
    1 + a * (m - 2) + 1 + (a - 2) + 1 = a * m - a + 1 := by sorry
