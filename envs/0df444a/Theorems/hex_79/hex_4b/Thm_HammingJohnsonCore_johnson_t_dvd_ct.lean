-- Prove2me | Theorems.hex_79.hex_4b.Thm_HammingJohnsonCore_johnson_t_dvd_ct
-- name    : HammingJohnsonCore.johnson_t_dvd_ct
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:30.489433+00:00
-- url     : https://prove2.me/theorems/794b3a0d-a9ad-5e85-9ab5-d7ecd2b70117
-- title:
--   Johnson t dvd ct: 9. Johnson graph divisibility chain: c * t | n * c * t and t | c * t
-- statement:
--   9. Johnson graph divisibility chain: c * t | n * c * t and t | c * t.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.johnson_t_dvd_ct` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L167-L170

theorem HammingJohnsonCore.johnson_t_dvd_ct (c t : Nat) :
    t ∣ (c * t) := by sorry
