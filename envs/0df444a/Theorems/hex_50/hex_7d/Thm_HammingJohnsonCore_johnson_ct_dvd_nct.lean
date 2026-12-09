-- Prove2me | Theorems.hex_50.hex_7d.Thm_HammingJohnsonCore_johnson_ct_dvd_nct
-- name    : HammingJohnsonCore.johnson_ct_dvd_nct
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:36.10086+00:00
-- url     : https://prove2.me/theorems/507de094-336d-5e67-82c0-3a5e4d0dd488
-- title:
--   Johnson ct dvd nct (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.johnson_ct_dvd_nct` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L172-L174

theorem HammingJohnsonCore.johnson_ct_dvd_nct (n c t : Nat) :
    (c * t) ∣ (n * (c * t)) := by sorry
