-- Prove2me | Theorems.hex_ca.hex_ce.Thm_HammingJohnsonCore_hamming_chain_2
-- name    : HammingJohnsonCore.hamming_chain_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:25:31.239978+00:00
-- url     : https://prove2.me/theorems/cace9ff0-12aa-5d08-8934-6dba2b8c41ba
-- title:
--   Hamming chain 2 (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.hamming_chain_2` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L51-L61

theorem HammingJohnsonCore.hamming_chain_2 (d q : Nat) (hd : 2 ≤ d) :
    (d * q * (q - 1)) ∣ (d * (q - 1) * q ^ (d - 1)) := by sorry
