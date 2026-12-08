-- Prove2me | Theorems.hex_49.hex_58.Thm_LexTensorStrongSNFCore_turan_lap_div_step3
-- name    : LexTensorStrongSNFCore.turan_lap_div_step3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:59:06.415949+00:00
-- url     : https://prove2.me/theorems/4958029a-1b3a-58de-955a-a2f289c78c26
-- title:
--   Turan lap div step3: Turan L(K_a[E_m]) exact gcd-free divisibility chain step 3: (a - 1) * m * m divides a * ((a - 1) * m * m)
-- statement:
--   Turan L(K_a[E_m]) exact gcd-free divisibility chain step 3: (a - 1) * m * m divides a * ((a - 1) * m * m).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.turan_lap_div_step3` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L127-L129

theorem LexTensorStrongSNFCore.turan_lap_div_step3 (a m : Nat) : (a - 1) * m * m ∣ a * ((a - 1) * m * m) := by sorry
