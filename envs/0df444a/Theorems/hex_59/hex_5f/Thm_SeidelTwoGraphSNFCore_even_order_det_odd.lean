-- Prove2me | Theorems.hex_59.hex_5f.Thm_SeidelTwoGraphSNFCore_even_order_det_odd
-- name    : SeidelTwoGraphSNFCore.even_order_det_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:50:35.023215+00:00
-- url     : https://prove2.me/theorems/595f10a4-e3fb-578b-a9fb-385f739f3599
-- title:
--   Even order det odd: 1. Theorem 2.1: Even order n = 2*m implies (n - 1) is odd
-- statement:
--   1. Theorem 2.1: Even order n = 2*m implies (n - 1) is odd.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.even_order_det_odd` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L16-L19

theorem SeidelTwoGraphSNFCore.even_order_det_odd (m : Nat) (hm : m ≥ 1) :
    (2 * m - 1) % 2 = 1 := by sorry
