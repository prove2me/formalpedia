-- Prove2me | Theorems.hex_ab.hex_c2.Thm_UnitaryMultFiniteFree_thm13_stam_from_contraction
-- name    : UnitaryMultFiniteFree.thm13_stam_from_contraction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:12:00.016278+00:00
-- url     : https://prove2.me/theorems/abc236e7-f5a2-54ce-86b5-607e54d91a65
-- title:
--   Thm13 stam from contraction (ARR-2026-58BTC6TXED819AXF)
-- statement:
--   Formalized theorem `UnitaryMultFiniteFree.thm13_stam_from_contraction` from **Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, and Unitary Stam for n in {2, 3, 4}** (`ARR-2026-58BTC6TXED819AXF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L262-L300

theorem UnitaryMultFiniteFree.thm13_stam_from_contraction (PhiR PhiP PhiQ N : Int)
    (hR : 0 < PhiR) (hP : 0 < PhiP) (hQ : 0 < PhiQ)
    (hContr : N ≤ PhiR)
    (hCS : PhiR * PhiR * ((PhiP + PhiQ) * (PhiP + PhiQ)) ≤ N * (PhiQ * PhiQ * PhiP + PhiP * PhiP * PhiQ)) :
    PhiR * (PhiP + PhiQ) ≤ PhiP * PhiQ := by sorry
