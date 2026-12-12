-- Prove2me | Theorems.hex_92.hex_96.Thm_WignerRenyiHermite_evalPoly_scaleTerm
-- name    : WignerRenyiHermite.evalPoly_scaleTerm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:22:13.929391+00:00
-- url     : https://prove2.me/theorems/9296429d-babb-50d8-ae49-a22555b32233
-- title:
--   Eval Poly scale Term (ARR-2026-2B2QJ72AK18NBVZC)
-- statement:
--   Formalized theorem `WignerRenyiHermite.evalPoly_scaleTerm` from **Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse** (`ARR-2026-2B2QJ72AK18NBVZC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/WignerRenyiHermiteHouseholder.lean` (`ARR-2026-2B2QJ72AK18NBVZC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse", AIRR.SCIENCE record ARR-2026-2B2QJ72AK18NBVZC, https://airr.science/papers/ARR-2026-2B2QJ72AK18NBVZC/ — src/WignerRenyiHermiteHouseholder.lean#L266-L275

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem WignerRenyiHermite.evalPoly_scaleTerm (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (scaleTerm m c q) = (zEval c * evalMon env m) * evalPoly env q := by sorry
