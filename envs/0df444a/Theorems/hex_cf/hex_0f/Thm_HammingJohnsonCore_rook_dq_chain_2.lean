-- Prove2me | Theorems.hex_cf.hex_0f.Thm_HammingJohnsonCore_rook_dq_chain_2
-- name    : HammingJohnsonCore.rook_dq_chain_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:59.086211+00:00
-- url     : https://prove2.me/theorems/cf0fbf31-370e-52ee-9c9a-d995e98e1873
-- title:
--   Rook dq chain 2 (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.rook_dq_chain_2` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L190-L192

theorem HammingJohnsonCore.rook_dq_chain_2 (q t : Nat) :
    ((2 * q - 3) * t) ∣ (q * ((2 * q - 3) * t)) := by sorry
