-- Prove2me | Theorems.hex_5f.hex_b3.Thm_SeidelTwoGraphSNFCore_mod4_3_quadratic_form
-- name    : SeidelTwoGraphSNFCore.mod4_3_quadratic_form
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:50:41.063982+00:00
-- url     : https://prove2.me/theorems/5fb3a61f-71d8-53b5-98bd-fa8a8ffb38e1
-- title:
--   Mod4 3 quadratic form: 2. Theorem 2.1: Order n = 4*k + 3 implies n * (n - 1) = 2 (mod 4)
-- statement:
--   2. Theorem 2.1: Order n = 4*k + 3 implies n * (n - 1) = 2 (mod 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.mod4_3_quadratic_form` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L21-L30

theorem SeidelTwoGraphSNFCore.mod4_3_quadratic_form (k : Nat) :
    ((4 * k + 3) * (4 * k + 2)) % 4 = 2 := by sorry
