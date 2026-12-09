-- Prove2me | Theorems.hex_91.hex_60.Thm_DistanceLaplacianSNFCore_paley_mL_exact
-- name    : DistanceLaplacianSNFCore.paley_mL_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:49:29.099905+00:00
-- url     : https://prove2.me/theorems/9160fa36-cfab-56ad-b52e-8eba4c961618
-- title:
--   Paley m L exact: Exact integrality of m_L = (9*q - 1) / 4 for q = 4*t + 1
-- statement:
--   Exact integrality of m_L = (9*q - 1) / 4 for q = 4*t + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.paley_mL_exact` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L148-L150

theorem DistanceLaplacianSNFCore.paley_mL_exact (t : Nat) : 4 * (9 * t + 2) = 9 * (4 * t + 1) - 1 := by sorry
