-- Prove2me | Theorems.hex_87.hex_f4.Thm_SeidelTwoGraphSNFCore_sub_four_mod4
-- name    : SeidelTwoGraphSNFCore.sub_four_mod4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:50:52.489027+00:00
-- url     : https://prove2.me/theorems/87f4e890-9716-5462-8abd-6d6a9477e8ed
-- title:
--   Sub four mod4: 4. Theorem 2.1: Subtracting 4 * E preserves residue mod 4 for any natural number Q >= 4*E
-- statement:
--   4. Theorem 2.1: Subtracting 4 * E preserves residue mod 4 for any natural number Q >= 4*E.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.sub_four_mod4` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L39-L42

theorem SeidelTwoGraphSNFCore.sub_four_mod4 (Q E : Nat) (h : Q ≥ 4 * E) :
    (Q - 4 * E) % 4 = Q % 4 := by sorry
