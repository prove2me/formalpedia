-- Prove2me | Theorems.hex_8e.hex_6b.Thm_SeidelTwoGraphSNFCore_conference_order_even
-- name    : SeidelTwoGraphSNFCore.conference_order_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:52:29.107566+00:00
-- url     : https://prove2.me/theorems/8e6b0c13-74e9-5275-bb1a-cb23683db3a7
-- title:
--   Conference order even: 20. Theorem 5.1: Square-free conference order n = 4*k + 2 is even, matching Theorem 2.1 odd-det law
-- statement:
--   20. Theorem 5.1: Square-free conference order n = 4*k + 2 is even, matching Theorem 2.1 odd-det law.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.conference_order_even` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L180-L183

theorem SeidelTwoGraphSNFCore.conference_order_even (k : Nat) :
    ((4 * k + 1) + 1) % 2 = 0 := by sorry
