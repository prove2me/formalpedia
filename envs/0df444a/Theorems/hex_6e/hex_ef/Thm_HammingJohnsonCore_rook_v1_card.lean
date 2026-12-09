-- Prove2me | Theorems.hex_6e.hex_ef.Thm_HammingJohnsonCore_rook_v1_card
-- name    : HammingJohnsonCore.rook_v1_card
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:41.965033+00:00
-- url     : https://prove2.me/theorems/6eef2502-0984-574c-af87-092d2d1fca26
-- title:
--   Rook v1 card: 10. H(2, q) disjoint V1/V2 exact cardinality 2 + (q-3) + 2 + (q-2) = 2q - 1
-- statement:
--   10. H(2, q) disjoint V1/V2 exact cardinality 2 + (q-3) + 2 + (q-2) = 2q - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.rook_v1_card` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L176-L179

theorem HammingJohnsonCore.rook_v1_card (q : Nat) (hq : 4 ≤ q) :
    2 + (q - 3) + 2 + (q - 2) = 2 * q - 1 := by sorry
