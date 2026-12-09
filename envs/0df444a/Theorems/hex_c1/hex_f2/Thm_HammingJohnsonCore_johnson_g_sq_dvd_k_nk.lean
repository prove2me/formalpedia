-- Prove2me | Theorems.hex_c1.hex_f2.Thm_HammingJohnsonCore_johnson_g_sq_dvd_k_nk
-- name    : HammingJohnsonCore.johnson_g_sq_dvd_k_nk
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:27:16.597807+00:00
-- url     : https://prove2.me/theorems/c1f2cece-d9f7-5177-a54a-3106d6fec440
-- title:
--   Johnson g sq dvd k nk (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.johnson_g_sq_dvd_k_nk` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L143-L145

theorem HammingJohnsonCore.johnson_g_sq_dvd_k_nk (n k : Nat) (hk : k ≤ n) :
    (Nat.gcd n k * Nat.gcd n k) ∣ (k * (n - k)) := by sorry
