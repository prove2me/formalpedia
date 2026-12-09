-- Prove2me | Theorems.hex_c2.hex_11.Thm_HammingJohnsonCore_pow_ge_hamming_2r_base
-- name    : HammingJohnsonCore.pow_ge_hamming_2r_base
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:25:48.908788+00:00
-- url     : https://prove2.me/theorems/c2115365-2999-580f-afb9-de47bf6e588f
-- title:
--   Pow ge hamming 2r base: 5. Exponential-linear bound 2*(d*(q-1)+1) <= q^d for d >= 3, q >= 2
-- statement:
--   5. Exponential-linear bound 2*(d*(q-1)+1) <= q^d for d >= 3, q >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.pow_ge_hamming_2r_base` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L78-L98

theorem HammingJohnsonCore.pow_ge_hamming_2r_base (q : Nat) (hq : 2 ≤ q) :
    2 * (3 * (q - 1) + 1) ≤ q ^ 3 := by sorry
