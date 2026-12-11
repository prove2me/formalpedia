-- Prove2me | Theorems.hex_62.hex_f6.Thm_UnitaryMultFiniteFree_int_mul_pos
-- name    : UnitaryMultFiniteFree.int_mul_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:10:20.401245+00:00
-- url     : https://prove2.me/theorems/62f66de9-cb3f-5bd4-b8c3-1876ee1ed2a8
-- title:
--   Int mul pos (ARR-2026-58BTC6TXED819AXF)
-- statement:
--   Formalized theorem `UnitaryMultFiniteFree.int_mul_pos` from **Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, and Unitary Stam for n in {2, 3, 4}** (`ARR-2026-58BTC6TXED819AXF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L40-L41

theorem UnitaryMultFiniteFree.int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry
