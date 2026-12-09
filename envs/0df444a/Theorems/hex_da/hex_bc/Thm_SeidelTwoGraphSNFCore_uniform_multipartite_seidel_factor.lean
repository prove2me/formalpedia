-- Prove2me | Theorems.hex_da.hex_bc.Thm_SeidelTwoGraphSNFCore_uniform_multipartite_seidel_factor
-- name    : SeidelTwoGraphSNFCore.uniform_multipartite_seidel_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:51:28.849688+00:00
-- url     : https://prove2.me/theorems/dabcd7a7-621a-54b0-ae7d-8a25949967b8
-- title:
--   Uniform multipartite seidel factor: 10. Theorem 4.1: Uniform K_{m,...,m} Seidel determinant factor check:
-- statement:
--   10. Theorem 4.1: Uniform K_{m,...,m} Seidel determinant factor check:
--       k * m - (2 * m - 1) = (k - 2) * m + 1 for k >= 2, m >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.uniform_multipartite_seidel_factor` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L80-L92

theorem SeidelTwoGraphSNFCore.uniform_multipartite_seidel_factor (k m : Nat) (hk : k ≥ 2) (hm : m ≥ 1) :
    k * m - (2 * m - 1) = (k - 2) * m + 1 := by sorry
