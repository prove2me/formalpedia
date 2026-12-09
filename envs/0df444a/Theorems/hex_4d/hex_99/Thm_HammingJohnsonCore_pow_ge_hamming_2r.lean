-- Prove2me | Theorems.hex_4d.hex_99.Thm_HammingJohnsonCore_pow_ge_hamming_2r
-- name    : HammingJohnsonCore.pow_ge_hamming_2r
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:27:11.189601+00:00
-- url     : https://prove2.me/theorems/4d993902-d082-5d90-806e-8d05011b9f2f
-- title:
--   Pow ge hamming 2r (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.pow_ge_hamming_2r` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L100-L119

theorem HammingJohnsonCore.pow_ge_hamming_2r (d q : Nat) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    2 * (d * (q - 1) + 1) ≤ q ^ d := by sorry
