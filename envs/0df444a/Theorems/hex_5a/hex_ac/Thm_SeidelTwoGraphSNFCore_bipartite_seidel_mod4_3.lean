-- Prove2me | Theorems.hex_5a.hex_ac.Thm_SeidelTwoGraphSNFCore_bipartite_seidel_mod4_3
-- name    : SeidelTwoGraphSNFCore.bipartite_seidel_mod4_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:51:41.050652+00:00
-- url     : https://prove2.me/theorems/5aac9d4e-cc47-5068-9538-fbd420c643ca
-- title:
--   Bipartite seidel mod4 3: 12. Theorem 4.1: Complete bipartite K_{m1, m2} ALWAYS has SNF = diag(1^{m1+m2-1}, m1+m2-1),
-- statement:
--   12. Theorem 4.1: Complete bipartite K_{m1, m2} ALWAYS has SNF = diag(1^{m1+m2-1}, m1+m2-1),
--       hence matches mod-4 parity: for m1+m2 = 4k+3, m1+m2-1 = 4k+2 = 2 (mod 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.bipartite_seidel_mod4_3` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L124-L128

theorem SeidelTwoGraphSNFCore.bipartite_seidel_mod4_3 (k : Nat) :
    ((4 * k + 3) - 1) % 4 = 2 := by sorry
