-- Prove2me | Theorems.hex_69.hex_a8.Thm_UnitaryMultFiniteFree_thm04_unitary_top_left_pos
-- name    : UnitaryMultFiniteFree.thm04_unitary_top_left_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:11:53.926717+00:00
-- url     : https://prove2.me/theorems/69a866ec-edf8-5a15-ba43-06a8aa6d623f
-- title:
--   Thm04 unitary top left pos (ARR-2026-58BTC6TXED819AXF)
-- statement:
--   Formalized theorem `UnitaryMultFiniteFree.thm04_unitary_top_left_pos` from **Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, and Unitary Stam for n in {2, 3, 4}** (`ARR-2026-58BTC6TXED819AXF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L100-L107

theorem UnitaryMultFiniteFree.thm04_unitary_top_left_pos (n D2 A B : Int)
    (hn : 2 ≤ n) (hA : A < D2) (hB : B < D2) :
    0 < n * ((D2 * D2 - A * B) - B * (D2 - A) - A * (D2 - B)) := by sorry
