-- Prove2me | Theorems.hex_d1.hex_40.Thm_OV99_n5_balanced_spectral_gap_half
-- name    : OV99.n5_balanced_spectral_gap_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:54:17.906279+00:00
-- url     : https://prove2.me/theorems/d1407e68-391f-5cb8-8e26-5e5946f1eedc
-- title:
--   N5 balanced spectral gap half: Theorem 25 (Bonus Sharp Spectral Spread Bound lambda_1 - lambda_3 >= 1/2 for Balanced n=5):
-- statement:
--   Theorem 25 (Bonus Sharp Spectral Spread Bound lambda_1 - lambda_3 >= 1/2 for Balanced n=5):
--       For any rational t = p / q in [0, 2/3] (0 <= 3*p <= 2*q, q > 0):
--         h(t) - 1/2 = (2*q - 3*p) * (12*q^2 + 47*p*q - 10*p^2) / (2 * (11*q - 4*p) * (16*q^2 - 4*p*q - 5*p^2)) >= 0,
--       with equality iff 3*p = 2*q (i.e. t = 2/3, the regular triangular bipyramid!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV99.n5_balanced_spectral_gap_half` from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L2388-L2440

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.n5_balanced_spectral_gap_half (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) (hle : 3 * p ≤ 2 * q) :
    let d1 := 11 * q - 4 * p
    let d2 := 16 * q * q - 4 * p * q - 5 * p * p
    let num := (2 * q - 3 * p) * (12 * q * q + 47 * p * q - 10 * p * p)
    2 * (5 * (4 * q - p) * d2 - 5 * (4 * q - p) * q * d1) - d1 * d2 = num ∧
    0 < d1 ∧ 0 < d2 ∧ 0 ≤ num ∧ (num = 0 ↔ 3 * p = 2 * q) := by sorry
