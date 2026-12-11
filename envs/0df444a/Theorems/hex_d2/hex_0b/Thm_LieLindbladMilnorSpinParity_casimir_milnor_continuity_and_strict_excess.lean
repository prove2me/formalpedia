-- Prove2me | Theorems.hex_d2.hex_0b.Thm_LieLindbladMilnorSpinParity_casimir_milnor_continuity_and_strict_excess
-- name    : LieLindbladMilnorSpinParity.casimir_milnor_continuity_and_strict_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:06:53.139082+00:00
-- url     : https://prove2.me/theorems/d20b8ac6-1c47-52ee-96de-a1a6c0d9facd
-- title:
--   Casimir milnor continuity and strict excess: Theorem 3 (Exact Continuity at `lam = 1`, Strict Excess at `kappa = 1/(2*lam)`, and Root Bracket):
-- statement:
--   Theorem 3 (Exact Continuity at `lam = 1`, Strict Excess at `kappa = 1/(2*lam)`, and Root Bracket):
--       Directly unfolds `casimirMilnorHom` to prove for ALL `d >= 2` and ALL `lam > 1`:
--       (a) `casimirMilnorHom d 1 1 2 = 0` (`kappa = 1/2` is an exact root at `lam = 1`).
--       (b) At `p = 1, q = 2*lam` (`kappa = 1/(2*lam)`), `casimirMilnorHom d lam 1 (2*lam) = 16*lam^4*(lam - 1) > 0`.
--       (c) At `p = 2*lam - 1, q = 2*lam` (`kappa = 1 - 1/(2*lam)`),
--           `casimirMilnorHom d lam (2*lam - 1) (2*lam) = -16*(d^2 - 2)*lam^5*(lam - 1) < 0`.
--       Together with positive leading `p^2`-coefficient `4*lam^2*(2*lam^2 + 1) > 0`, the intermediate value
--       theorem forces the smaller root strictly inside `(1/(2*lam), 1 - 1/(2*lam))` for ALL `d >= 2, lam > 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.casimir_milnor_continuity_and_strict_excess` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L73-L109

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.casimir_milnor_continuity_and_strict_excess (d lam : Int) (hd : 2 ≤ d) (hlam : 1 < lam) :
    (casimirMilnorHom d 1 1 2 = 0) ∧
    (casimirMilnorHom d lam 1 (2 * lam) = 16 * lam * lam * lam * lam * (lam - 1)) ∧
    (0 < casimirMilnorHom d lam 1 (2 * lam)) ∧
    (casimirMilnorHom d lam (2 * lam - 1) (2 * lam) = -16 * (d * d - 2) * lam * lam * lam * lam * lam * (lam - 1)) ∧
    (casimirMilnorHom d lam (2 * lam - 1) (2 * lam) < 0) := by sorry
