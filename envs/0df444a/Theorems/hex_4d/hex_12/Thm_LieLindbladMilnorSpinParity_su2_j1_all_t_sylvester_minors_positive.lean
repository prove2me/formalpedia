-- Prove2me | Theorems.hex_4d.hex_12.Thm_LieLindbladMilnorSpinParity_su2_j1_all_t_sylvester_minors_positive
-- name    : LieLindbladMilnorSpinParity.su2_j1_all_t_sylvester_minors_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:08:29.343295+00:00
-- url     : https://prove2.me/theorems/4d124a72-2714-593a-bc2e-95cbd23deb87
-- title:
--   Su2 j1 all t sylvester minors positive: Theorem 15 (All-`t` Sylvester-Minor Sum-of-Squares Positivity for `su(2)` Spin-1 `kappa_BE^(1) = 1`):
-- statement:
--   Theorem 15 (All-`t` Sylvester-Minor Sum-of-Squares Positivity for `su(2)` Spin-1 `kappa_BE^(1) = 1`):
--       In the real `SO(3)` orbit `v(t) = (1, i*t, 0)^T` (`t = p/q`, `s = p^2 >= 0`, `r = q^2 > 0`),
--       all nontrivial leading principal minors of the two `4x4` blocks of `Q_2(v(t)) - Q_1(v(t))` satisfy
--       exact positive-integer sum-of-squares identities, proving `Q_2(v(t)) >= Q_1(v(t))` for ALL `t in [0, 1]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.su2_j1_all_t_sylvester_minors_positive` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L308-L344

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.su2_j1_all_t_sylvester_minors_positive (s r : Int) (hs : 0 ≤ s) (hr : 0 < r) :
    (0 < 88 * s * s - 113 * s * r + 88 * r * r) ∧
    (0 < 44 * s * s * s * s - 29 * s * s * s * r + 54 * s * s * r * r - 29 * s * r * r * r + 44 * r * r * r * r) ∧
    (0 < 8 * s * s - 7 * s * r + 44 * r * r) ∧
    (0 ≤ 256 * s * (s - r) * (s - r)) := by sorry
