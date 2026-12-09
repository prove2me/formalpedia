-- Prove2me | Theorems.hex_63.hex_c7.Thm_HammingJohnsonCore_johnson_gcd_dvd_k
-- name    : HammingJohnsonCore.johnson_gcd_dvd_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:06.70016+00:00
-- url     : https://prove2.me/theorems/63c78f73-9b42-55cb-8d81-e9ea4679e16d
-- title:
--   Johnson gcd dvd k: 7. Johnson graph J(n, k): g = gcd(n, k) divides BOTH k and n - k, so g | k*(n-k)/g
-- statement:
--   7. Johnson graph J(n, k): g = gcd(n, k) divides BOTH k and n - k, so g | k*(n-k)/g.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.johnson_gcd_dvd_k` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L132-L135

theorem HammingJohnsonCore.johnson_gcd_dvd_k (n k : Nat) :
    Nat.gcd n k ∣ k := by sorry
