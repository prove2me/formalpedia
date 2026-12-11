-- Prove2me | Theorems.hex_4a.hex_e6.Thm_LieLindbladMilnorSpinParity_qubit_subr_w3_zero_schur_complement
-- name    : LieLindbladMilnorSpinParity.qubit_subr_w3_zero_schur_complement
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:07:25.381724+00:00
-- url     : https://prove2.me/theorems/4ae6412b-46a7-5ddc-90ff-68a4a2b1b7fd
-- title:
--   Qubit subr w3 zero schur complement: Theorem 7 (Exact Sub-Riemannian `w3 = 0` Schur Complement on the Kramers `3x3` Block):
-- statement:
--   Theorem 7 (Exact Sub-Riemannian `w3 = 0` Schur Complement on the Kramers `3x3` Block):
--       At `w3 = 0`, the `(3, 3)` entry of `4*(M_2^(3) - k M_1^(3))` is `a_33 = w1*w2 > 0` while
--       `g_3 in ker(Q_1)`. Clearing by `a_33 = w1*w2`, the exact `2x2` Schur complement entries
--       `a_33 * a_ij - a_i3 * a_j3` (`i, j in {1, 2}`) collapse identically to the diagonal matrix
--       `diag(2 * w1^2 * w2 * (w1 - k), 2 * w1 * w2^2 * (w2 - k))`, proving `kappa_BE^cb = min(w1, w2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.qubit_subr_w3_zero_schur_complement` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L171-L186

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.qubit_subr_w3_zero_schur_complement (w1 w2 k : Int) :
    let a11 := 2 * w1 * w1 + w1 * w2 - 2 * k * w1
    let a22 := 2 * w2 * w2 + w1 * w2 - 2 * k * w2
    let a33 := w1 * w2
    let a12 := w1 * w2
    let a13 := -w1 * w2
    let a23 := -w1 * w2
    (a33 * a11 - a13 * a13 = 2 * w1 * w1 * w2 * (w1 - k)) ∧
    (a33 * a22 - a23 * a23 = 2 * w1 * w2 * w2 * (w2 - k)) ∧
    (a33 * a12 - a13 * a23 = 0) := by sorry
