-- Prove2me | Theorems.hex_b6.hex_0f.Thm_SeidelTwoGraphSNFCore_multipartite_seidel_count
-- name    : SeidelTwoGraphSNFCore.multipartite_seidel_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:51:22.993331+00:00
-- url     : https://prove2.me/theorems/b60f669a-ee1f-55d3-af86-c6a0b07f83ae
-- title:
--   Multipartite seidel count: 9. Theorem 4.1: Factor count balance (N - k + 1) + (k - 2) + 1 = N for k >= 2, N >= k
-- statement:
--   9. Theorem 4.1: Factor count balance (N - k + 1) + (k - 2) + 1 = N for k >= 2, N >= k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.multipartite_seidel_count` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L75-L78

theorem SeidelTwoGraphSNFCore.multipartite_seidel_count (N k : Nat) (hk : k ≥ 2) (hN : N ≥ k) :
    (N - k + 1) + (k - 2) + 1 = N := by sorry
