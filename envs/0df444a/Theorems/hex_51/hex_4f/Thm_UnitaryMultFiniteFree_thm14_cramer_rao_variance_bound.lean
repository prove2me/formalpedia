-- Prove2me | Theorems.hex_51.hex_4f.Thm_UnitaryMultFiniteFree_thm14_cramer_rao_variance_bound
-- name    : UnitaryMultFiniteFree.thm14_cramer_rao_variance_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:11:30.379933+00:00
-- url     : https://prove2.me/theorems/514f9d18-5439-5fa3-b21a-6897d7ecfde1
-- title:
--   Thm14 cramer rao variance bound: ! ### Theorem 14: Exact Unitary Cramér-Rao Algebraic Step (ALL n >= 2)
-- statement:
--   ! ### Theorem 14: Exact Unitary Cramér-Rao Algebraic Step (ALL n >= 2)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnitaryMultFiniteFree.thm14_cramer_rao_variance_bound` from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L304-L320

theorem UnitaryMultFiniteFree.thm14_cramer_rao_variance_bound (n C2 S Phi : Int)
    (hn : 0 < n) (hPhi : 0 ≤ Phi)
    (hVar : S * S ≤ n * C2)
    (hCS : (n - 1) * (n - 1) * (S * S) ≤ 4 * Phi * (n - C2)) :
    n * (n - 1) * (n - 1) * (S * S) ≤ 4 * Phi * (n * n - S * S) := by sorry
