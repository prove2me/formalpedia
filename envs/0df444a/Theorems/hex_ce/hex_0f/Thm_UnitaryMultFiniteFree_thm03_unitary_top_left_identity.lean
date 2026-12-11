-- Prove2me | Theorems.hex_ce.hex_0f.Thm_UnitaryMultFiniteFree_thm03_unitary_top_left_identity
-- name    : UnitaryMultFiniteFree.thm03_unitary_top_left_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:10:37.964201+00:00
-- url     : https://prove2.me/theorems/ce0fcaa3-455d-5cf7-95ac-93f41bb08301
-- title:
--   Thm03 unitary top left identity: ! ### Theorem 3-4: Dual Unitary S^1 Centered-Root Contraction Identity (ALL n >= 2)
-- statement:
--   ! ### Theorem 3-4: Dual Unitary S^1 Centered-Root Contraction Identity (ALL n >= 2)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnitaryMultFiniteFree.thm03_unitary_top_left_identity` from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L86-L98

theorem UnitaryMultFiniteFree.thm03_unitary_top_left_identity (n D2 A B : Int) :
    n * ((D2 * D2 - A * B) - B * (D2 - A) - A * (D2 - B))
    = n * ((D2 - A) * (D2 - B)) := by sorry
