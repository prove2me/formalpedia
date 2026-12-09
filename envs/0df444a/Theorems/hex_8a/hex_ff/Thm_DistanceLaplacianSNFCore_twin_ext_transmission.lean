-- Prove2me | Theorems.hex_8a.hex_ff.Thm_DistanceLaplacianSNFCore_twin_ext_transmission
-- name    : DistanceLaplacianSNFCore.twin_ext_transmission
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:48:17.43104+00:00
-- url     : https://prove2.me/theorems/8aff3efe-196a-5cd2-8fa4-e47ef9e117ee
-- title:
--   Twin ext transmission: External transmission identity for a twin class of size m >= 1 with
-- statement:
--   External transmission identity for a twin class of size m >= 1 with
--       internal distance c in {1, 2} and total transmission t >= (m - 1) * c:
--       (t + c) - m * c = t - (m - 1) * c.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.twin_ext_transmission` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L28-L37

theorem DistanceLaplacianSNFCore.twin_ext_transmission (m c t : Nat) (hm : 1 <= m) (ht : (m - 1) * c <= t) :
    (t + c) - m * c = t - (m - 1) * c := by sorry
