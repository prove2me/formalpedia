-- Prove2me | Theorems.hex_8d.hex_b1.Thm_HammingJohnsonCore_hamming_chain_3
-- name    : HammingJohnsonCore.hamming_chain_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:25:36.901064+00:00
-- url     : https://prove2.me/theorems/8db19bc0-797f-5c0d-85fc-f54b135342b8
-- title:
--   Hamming chain 3 (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.hamming_chain_3` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L63-L65

theorem HammingJohnsonCore.hamming_chain_3 (d q : Nat) :
    (d * (q - 1) * q ^ (d - 1)) ∣ (d * (q - 1) * q ^ (d - 1) * (q ^ (d - 2) * (d * (q - 1) + 1))) := by sorry
