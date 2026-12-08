-- Prove2me | Theorems.hex_ae.hex_12.Thm_LexTensorStrongSNFCore_turan_signless_div_step34
-- name    : LexTensorStrongSNFCore.turan_signless_div_step34
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:59:12.508989+00:00
-- url     : https://prove2.me/theorems/ae127da3-e2e9-5f85-977a-d9ff3a755356
-- title:
--   Turan signless div step34: Turan Q(K_a[E_m]) exact gcd-free divisibility chain step 3 & 4:
-- statement:
--   Turan Q(K_a[E_m]) exact gcd-free divisibility chain step 3 & 4:
--       (a - 1) * m * m divides (a - 2) * ((a - 1) * m * m) and that divides 2 * ((a - 2) * ((a - 1) * m * m)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.turan_signless_div_step34` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L131-L136

theorem LexTensorStrongSNFCore.turan_signless_div_step34 (a m : Nat) :
    ((a - 1) * m * m ∣ (a - 2) * ((a - 1) * m * m)) ∧
    ((a - 2) * ((a - 1) * m * m) ∣ 2 * ((a - 2) * ((a - 1) * m * m))) := by sorry
