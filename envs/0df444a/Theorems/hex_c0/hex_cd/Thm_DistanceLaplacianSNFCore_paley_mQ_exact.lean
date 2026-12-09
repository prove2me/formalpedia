-- Prove2me | Theorems.hex_c0.hex_cd.Thm_DistanceLaplacianSNFCore_paley_mQ_exact
-- name    : DistanceLaplacianSNFCore.paley_mQ_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:49:34.895855+00:00
-- url     : https://prove2.me/theorems/c0cd35a1-afa6-5459-a0b7-898edf92b50c
-- title:
--   Paley m Q exact: Exact integrality of m_Q = (9*q^2 - 37*q + 36) / 4 for q = 4*t + 1 (t >= 1)
-- statement:
--   Exact integrality of m_Q = (9*q^2 - 37*q + 36) / 4 for q = 4*t + 1 (t >= 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.paley_mQ_exact` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L152-L176

theorem DistanceLaplacianSNFCore.paley_mQ_exact (t : Nat) (ht : 1 <= t) :
    4 * (36 * t * t - 19 * t + 2) + 37 * (4 * t + 1) =
      9 * (4 * t + 1) * (4 * t + 1) + 36 := by sorry
