-- Prove2me | Theorems.hex_8e.hex_5d.Thm_SeidelTwoGraphSNFCore_paley_pow_step
-- name    : SeidelTwoGraphSNFCore.paley_pow_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:52:10.633539+00:00
-- url     : https://prove2.me/theorems/8e5db17a-27a0-544e-ae09-3b743e68c2e7
-- title:
--   Paley pow step: 17. Theorem 5.1(ii): Paley determinant-cofactor power law: q^(2k-1) * q = q^(2k) for k >= 1
-- statement:
--   17. Theorem 5.1(ii): Paley determinant-cofactor power law: q^(2k-1) * q = q^(2k) for k >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.paley_pow_step` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L161-L166

theorem SeidelTwoGraphSNFCore.paley_pow_step (q k : Nat) (hk : k ≥ 1) :
    q ^ (2 * k - 1) * q = q ^ (2 * k) := by sorry
