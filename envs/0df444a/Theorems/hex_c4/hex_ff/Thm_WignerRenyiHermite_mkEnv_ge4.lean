-- Prove2me | Theorems.hex_c4.hex_ff.Thm_WignerRenyiHermite_mkEnv_ge4
-- name    : WignerRenyiHermite.mkEnv_ge4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:20:49.368618+00:00
-- url     : https://prove2.me/theorems/c4ffbbcb-3140-5e75-a1cc-f064ecbf83a7
-- title:
--   Mk Env ge4 (ARR-2026-2B2QJ72AK18NBVZC)
-- statement:
--   Formalized theorem `WignerRenyiHermite.mkEnv_ge4` from **Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse** (`ARR-2026-2B2QJ72AK18NBVZC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/WignerRenyiHermiteHouseholder.lean` (`ARR-2026-2B2QJ72AK18NBVZC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse", AIRR.SCIENCE record ARR-2026-2B2QJ72AK18NBVZC, https://airr.science/papers/ARR-2026-2B2QJ72AK18NBVZC/ — src/WignerRenyiHermiteHouseholder.lean#L332-L335

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem WignerRenyiHermite.mkEnv_ge4 (x0 x1 x2 x3 : Int) (i : Nat) (hi : i ≥ 4) : mkEnv x0 x1 x2 x3 i = mkEnv x0 x1 x2 x3 3 := by sorry
