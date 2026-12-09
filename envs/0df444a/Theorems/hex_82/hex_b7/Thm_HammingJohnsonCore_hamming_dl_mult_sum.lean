-- Prove2me | Theorems.hex_82.hex_b7.Thm_HammingJohnsonCore_hamming_dl_mult_sum
-- name    : HammingJohnsonCore.hamming_dl_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:25:19.554696+00:00
-- url     : https://prove2.me/theorems/82b71658-bf87-5812-9211-ad7608cd355d
-- title:
--   Hamming dl mult sum: 3. q-ary Hamming graph H(d, q): D^L(H(d,q)) multiplicity sum when 2*(d*(q-1)+1) <= q^d
-- statement:
--   3. q-ary Hamming graph H(d, q): D^L(H(d,q)) multiplicity sum when 2*(d*(q-1)+1) <= q^d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.hamming_dl_mult_sum` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L32-L42

theorem HammingJohnsonCore.hamming_dl_mult_sum (d q : Nat) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (hbound : 2 * (d * (q - 1) + 1) ≤ q ^ d) :
    (d * (q - 2) + 2) + (d - 2) + 1 + (q ^ d - 2 * (d * (q - 1) + 1)) + d + d * (q - 2) + 1 = q ^ d := by sorry
