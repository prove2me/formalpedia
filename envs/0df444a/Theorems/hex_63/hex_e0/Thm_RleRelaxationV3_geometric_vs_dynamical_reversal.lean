-- Prove2me | Theorems.hex_63.hex_e0.Thm_RleRelaxationV3_geometric_vs_dynamical_reversal
-- name    : RleRelaxationV3.geometric_vs_dynamical_reversal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:53:12.248175+00:00
-- url     : https://prove2.me/theorems/63e0db9f-88b0-592d-bd81-71019523902e
-- title:
--   Geometric vs dynamical reversal: Theorem 17 (Strict Geometric vs Dynamical Reversal — Table 1 Exact Rationals):
-- statement:
--   Theorem 17 (Strict Geometric vs Dynamical Reversal — Table 1 Exact Rationals):
--       At `u_alt = 139/200` vs `u_opt = 7/10`, `D^2(139/200) - D^2(7/10) = 38513/750000000 > 0`
--       while `gamma(7/10) - gamma(139/200) = 29/20000 > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RleRelaxationV3.geometric_vs_dynamical_reversal` from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L547-L560

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.geometric_vs_dynamical_reversal :
    let uOpt : Q := ⟨7, 10, by decide⟩
    let uAlt : Q := ⟨139, 200, by decide⟩
    qEq (distPoly uOpt) ⟨6239, 6250, by decide⟩ ∧
    qEq (distPoly uAlt) ⟨748718513, 750000000, by decide⟩ ∧
    qEq (qSub (distPoly uAlt) (distPoly uOpt)) ⟨38513, 750000000, by decide⟩ ∧
    qEq (k1dPoly uAlt) ⟨-429, 5000, by decide⟩ ∧
    qEq (s0Poly uAlt) ⟨-421, 15000, by decide⟩ ∧
    qEq (qSub qOne (qMul ⟨1, 4, by decide⟩ (qSub qOne (k1dPoly uAlt)))) ⟨14571, 20000, by decide⟩ ∧
    qEq (qSub ⟨73, 100, by decide⟩ ⟨14571, 20000, by decide⟩) ⟨29, 20000, by decide⟩ := by sorry
