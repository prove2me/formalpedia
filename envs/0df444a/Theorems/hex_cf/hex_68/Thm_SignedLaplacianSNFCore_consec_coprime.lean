-- Prove2me | Theorems.hex_cf.hex_68.Thm_SignedLaplacianSNFCore_consec_coprime
-- name    : SignedLaplacianSNFCore.consec_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:16:16.251984+00:00
-- url     : https://prove2.me/theorems/cf682087-61a5-5303-b853-c89ab2a283f4
-- title:
--   Consec coprime: 15. Consecutive integers (k - 2) and (k - 1) are always coprime for k >= 2
-- statement:
--   15. Consecutive integers (k - 2) and (k - 1) are always coprime for k >= 2
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.consec_coprime` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L80-L86

theorem SignedLaplacianSNFCore.consec_coprime (k : Nat) (hk : 2 <= k) : Nat.gcd (k - 2) (k - 1) = 1 := by sorry
