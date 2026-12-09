-- Prove2me | Theorems.hex_69.hex_68.Thm_HammingJohnsonCore_rook_dq_mult_sum
-- name    : HammingJohnsonCore.rook_dq_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:01.017693+00:00
-- url     : https://prove2.me/theorems/6968b3be-1490-565f-99e1-618fccdd42aa
-- title:
--   Rook dq mult sum (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.rook_dq_mult_sum` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L127-L130

theorem HammingJohnsonCore.rook_dq_mult_sum (q : Nat) (hq : 4 ≤ q) :
    (2 * q - 2) + (q * q - 4 * q + 4) + 1 + (2 * q - 4) + 1 = q * q := by sorry
