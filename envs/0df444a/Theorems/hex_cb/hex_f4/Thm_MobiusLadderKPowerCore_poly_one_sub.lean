-- Prove2me | Theorems.hex_cb.hex_f4.Thm_MobiusLadderKPowerCore_poly_one_sub
-- name    : MobiusLadderKPowerCore.poly_one_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:22:14.548217+00:00
-- url     : https://prove2.me/theorems/cbf4bf00-e8a3-54d0-bbad-74659850e093
-- title:
--   Poly one sub: Pure algebraic ring helper: (h+2p)(h+p) - (3h+4p)p = h^2 - 2p^2
-- statement:
--   Pure algebraic ring helper: (h+2p)(h+p) - (3h+4p)p = h^2 - 2p^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MobiusLadderKPowerCore.poly_one_sub` from `src/lean/MobiusLadderKPowerCore.lean` (`ARR-2026-3FRAF1JZN79X0TCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean#L209-L219

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem MobiusLadderKPowerCore.poly_one_sub (h p : Int) :
    (h + 2 * p) * (h + p) - (3 * h + 4 * p) * p = h * h - 2 * p * p := by sorry
