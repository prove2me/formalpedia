-- Prove2me | Theorems.hex_5d.hex_93.Thm_DistanceLaplacianSNFCore_twin_alpha_gap
-- name    : DistanceLaplacianSNFCore.twin_alpha_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:48:23.624656+00:00
-- url     : https://prove2.me/theorems/5d939812-ba4d-5351-80b0-1c1f3995ef31
-- title:
--   Twin alpha gap: Difference between DL twin factor (t + c) and DQ twin factor (t - c) is 2*c
-- statement:
--   Difference between DL twin factor (t + c) and DQ twin factor (t - c) is 2*c.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.twin_alpha_gap` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L39-L41

theorem DistanceLaplacianSNFCore.twin_alpha_gap (t c : Nat) (hc : c <= t) : (t + c) - (t - c) = 2 * c := by sorry
