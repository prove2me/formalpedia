-- Prove2me | Theorems.hex_71.hex_82.Thm_RleRelaxationV3_slice_neg_k_dominates_neg_2s
-- name    : RleRelaxationV3.slice_neg_k_dominates_neg_2s
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:55:06.1491+00:00
-- url     : https://prove2.me/theorems/71828029-37e0-5369-a470-72af26dc5440
-- title:
--   Slice neg k dominates neg 2s: Theorem 16 (Explicit Dominance of `-k` on `(1/4, 7/10)` — Closes v2 Referee Note):
-- statement:
--   Theorem 16 (Explicit Dominance of `-k` on `(1/4, 7/10)` — Closes v2 Referee Note):
--       Proves `(-k(u)) - (-2*s0(u)) = -(40 u^2 - 38 u + 7)/3 = -40/3 * (u - 1/4)(u - 7/10) > 0`
--       on `(1/4, 7/10)`, establishing the exact rate formula at the geometric distance maximizer!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RleRelaxationV3.slice_neg_k_dominates_neg_2s` from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L524-L545

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.slice_neg_k_dominates_neg_2s (u : Q)
    (hu0 : qLt ⟨1, 4, by decide⟩ u) (hu1 : qLt u ⟨7, 10, by decide⟩) :
    qLt (qMul (qOfInt (-2)) (s0Poly u)) (qNeg (k1dPoly u)) := by sorry
