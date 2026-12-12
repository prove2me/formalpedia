-- Prove2me | Theorems.hex_8f.hex_12.Thm_WignerRenyiHermite_zEval_zNeg
-- name    : WignerRenyiHermite.zEval_zNeg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:19:54.735948+00:00
-- url     : https://prove2.me/theorems/8f12f9b9-744b-5e44-a044-326eb99b24bf
-- title:
--   Z Eval z Neg (ARR-2026-2B2QJ72AK18NBVZC)
-- statement:
--   Formalized theorem `WignerRenyiHermite.zEval_zNeg` from **Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse** (`ARR-2026-2B2QJ72AK18NBVZC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/WignerRenyiHermiteHouseholder.lean` (`ARR-2026-2B2QJ72AK18NBVZC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse", AIRR.SCIENCE record ARR-2026-2B2QJ72AK18NBVZC, https://airr.science/papers/ARR-2026-2B2QJ72AK18NBVZC/ — src/WignerRenyiHermiteHouseholder.lean#L54-L55

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem WignerRenyiHermite.zEval_zNeg (a : ZPair) : zEval (zNeg a) = -(zEval a) := by sorry
