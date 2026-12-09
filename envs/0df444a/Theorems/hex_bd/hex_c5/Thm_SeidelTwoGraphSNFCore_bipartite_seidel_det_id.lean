-- Prove2me | Theorems.hex_bd.hex_c5.Thm_SeidelTwoGraphSNFCore_bipartite_seidel_det_id
-- name    : SeidelTwoGraphSNFCore.bipartite_seidel_det_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:51:34.881342+00:00
-- url     : https://prove2.me/theorems/bdc51fc1-5091-5274-9975-2a9265e5555b
-- title:
--   Bipartite seidel det id: 11. Theorem 4.1: Two-part K_{m1, m2} Seidel determinant identity:
-- statement:
--   11. Theorem 4.1: Two-part K_{m1, m2} Seidel determinant identity:
--       (2*m1 - 1)*(2*m2 - 1) + 1 = 2*m1*(2*m2 - 1) + 2*m2*(2*m1 - 1) ... wait:
--       m1*(2*m2-1) + m2*(2*m1-1) - (2*m1-1)*(2*m2-1) = m1 + m2 - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.bipartite_seidel_det_id` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L94-L122

theorem SeidelTwoGraphSNFCore.bipartite_seidel_det_id (m1 m2 : Nat) (h1 : m1 ≥ 1) (h2 : m2 ≥ 1) :
    (2 * m1 - 1) * (2 * m2 - 1) + (m1 + m2 - 1) =
      m1 * (2 * m2 - 1) + m2 * (2 * m1 - 1) := by sorry
