-- Prove2me | Theorems.hex_8e.hex_e5.Thm_SeidelTwoGraphSNFCore_lex_seidel_dim
-- name    : SeidelTwoGraphSNFCore.lex_seidel_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:51:04.963386+00:00
-- url     : https://prove2.me/theorems/8ee55ef0-6aa1-58c4-a608-3cd77a19fb26
-- title:
--   Lex seidel dim: 6. Theorem 3.1: Lexicographic blow-up G[K_m] / G[bar{K_m}] dimension balance
-- statement:
--   6. Theorem 3.1: Lexicographic blow-up G[K_m] / G[bar{K_m}] dimension balance.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.lex_seidel_dim` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L49-L56

theorem SeidelTwoGraphSNFCore.lex_seidel_dim (n m : Nat) (hm : m ≥ 1) :
    n * (m - 1) + n = n * m := by sorry
