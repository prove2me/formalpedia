-- Prove2me | Theorems.hex_c4.hex_f4.Thm_LieLindbladMilnorSpinParity_qubit_kramers_3x3_det_exact
-- name    : LieLindbladMilnorSpinParity.qubit_kramers_3x3_det_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:07:16.921104+00:00
-- url     : https://prove2.me/theorems/c4f40ab3-2b8e-5247-b37a-0bc3a03d2c0a
-- title:
--   Qubit kramers 3x3 det exact: Theorem 6 (Exact Symbolic `3x3` Kramers-Block Determinant = `-4 * qubitCubic` for ALL `(w1, w2, w3, k)`):
-- statement:
--   Theorem 6 (Exact Symbolic `3x3` Kramers-Block Determinant = `-4 * qubitCubic` for ALL `(w1, w2, w3, k)`):
--       In the Kramers decoupling coordinates `g_a = u_0 - sigma_a u_a`, the `6x6` forms on `ran(Q_1)`
--       factor as `M_i^(3) tensor I_2` with `4*(M_2^(3) - k M_1^(3))` having entries
--       `a_11 = 2*w1^2 + e2 - 2*k*w1` (cyclically) and `a_12 = w1*w2 - w1*w3 - w2*w3` (cyclically).
--       Its exact `3x3` determinant equals `-4 * qubitCubic w1 w2 w3 k` for ALL `(w1, w2, w3, k) in Z^4`,
--       yielding `det(M_2^(3) - k M_1^(3)) = -(1/16) P(k)` and (dividing by `det(G^(3)) = 1/4` and squaring)
--       `det_ONB(Q_2|_{ran(Q_1)} - k Q_1|_{ran(Q_1)}) = (1/16) P(k)^2` identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.qubit_kramers_3x3_det_exact` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L151-L169

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.qubit_kramers_3x3_det_exact (w1 w2 w3 k : Int) :
    let e2 := w1 * w2 + w2 * w3 + w3 * w1
    let a11 := 2 * w1 * w1 + e2 - 2 * k * w1
    let a22 := 2 * w2 * w2 + e2 - 2 * k * w2
    let a33 := 2 * w3 * w3 + e2 - 2 * k * w3
    let a12 := w1 * w2 - w1 * w3 - w2 * w3
    let a13 := w1 * w3 - w1 * w2 - w2 * w3
    let a23 := w2 * w3 - w1 * w2 - w1 * w3
    let det3 := a11 * (a22 * a33 - a23 * a23) - a12 * (a12 * a33 - a23 * a13) + a13 * (a12 * a23 - a22 * a13)
    det3 = -4 * qubitCubic w1 w2 w3 k := by sorry
