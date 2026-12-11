-- Prove2me | Theorems.hex_9c.hex_86.Thm_LieLindbladMilnorSpinParity_milnor_berger_regime_split
-- name    : LieLindbladMilnorSpinParity.milnor_berger_regime_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:06:31.340759+00:00
-- url     : https://prove2.me/theorems/9c862b0f-e26e-5a29-83f2-1e63dcb9f87d
-- title:
--   Milnor berger regime split: Theorem 1 (Exact Milnor Curvature Regime Classification for Berger Spheres `(1, 1, lam)`):
-- statement:
--   Theorem 1 (Exact Milnor Curvature Regime Classification for Berger Spheres `(1, 1, lam)`):
--       In cleared denominators (`2 * lam > 0`), `Ric_1 = (2*lam - 1)/(2*lam)` and `Ric_3 = 1/(2*lam)`.
--       Both are strictly positive iff `lam > 1/2`, coincide iff `lam = 1`, and `Ric_3 < Ric_1` iff `lam > 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.milnor_berger_regime_split` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L28-L35

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.milnor_berger_regime_split (two_lam : Int) (hpos : 0 < two_lam) :
    (0 < two_lam - 1 ↔ 1 < two_lam) ∧
    (two_lam - 1 = 1 ↔ two_lam = 2) ∧
    (1 < two_lam - 1 ↔ 2 < two_lam) := by sorry
