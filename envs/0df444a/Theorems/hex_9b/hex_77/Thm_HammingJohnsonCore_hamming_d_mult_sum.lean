-- Prove2me | Theorems.hex_9b.hex_77.Thm_HammingJohnsonCore_hamming_d_mult_sum
-- name    : HammingJohnsonCore.hamming_d_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:25:13.6798+00:00
-- url     : https://prove2.me/theorems/9b7771aa-1328-5109-8595-048145d07279
-- title:
--   Hamming d mult sum: 2. q-ary Hamming graph H(d, q): exact rank r = d*(q-1) + 1 and D(H(d,q)) multiplicity sum
-- statement:
--   2. q-ary Hamming graph H(d, q): exact rank r = d*(q-1) + 1 and D(H(d,q)) multiplicity sum.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.hamming_d_mult_sum` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L20-L30

theorem HammingJohnsonCore.hamming_d_mult_sum (d q : Nat) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (hbound : d * (q - 1) + 1 ≤ q ^ d) :
    (d * (q - 2) + 2) + (d - 2) + 1 + (q ^ d - (d * (q - 1) + 1)) = q ^ d := by sorry
