-- Prove2me | Theorems.hex_b6.hex_c0.Thm_WignerRenyiHermite_evalPoly_negPoly
-- name    : WignerRenyiHermite.evalPoly_negPoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:21:52.606499+00:00
-- url     : https://prove2.me/theorems/b6c00910-02f7-5e37-981c-72a47ca53810
-- title:
--   Eval Poly neg Poly (ARR-2026-2B2QJ72AK18NBVZC)
-- statement:
--   Formalized theorem `WignerRenyiHermite.evalPoly_negPoly` from **Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse** (`ARR-2026-2B2QJ72AK18NBVZC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/WignerRenyiHermiteHouseholder.lean` (`ARR-2026-2B2QJ72AK18NBVZC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse", AIRR.SCIENCE record ARR-2026-2B2QJ72AK18NBVZC, https://airr.science/papers/ARR-2026-2B2QJ72AK18NBVZC/ — src/WignerRenyiHermiteHouseholder.lean#L257-L264

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem WignerRenyiHermite.evalPoly_negPoly (env : Nat → Int) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by sorry
