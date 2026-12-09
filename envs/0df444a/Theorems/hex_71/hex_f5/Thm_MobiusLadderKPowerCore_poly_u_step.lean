-- Prove2me | Theorems.hex_71.hex_f5.Thm_MobiusLadderKPowerCore_poly_u_step
-- name    : MobiusLadderKPowerCore.poly_u_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:22:08.601867+00:00
-- url     : https://prove2.me/theorems/71f58c08-df73-5ff7-bffd-70c5c1d8655b
-- title:
--   Poly u step: Pure algebraic ring helper: 6(h+2p)(h+p) - hp = (3h+4p)(2h+3p)
-- statement:
--   Pure algebraic ring helper: 6(h+2p)(h+p) - hp = (3h+4p)(2h+3p).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MobiusLadderKPowerCore.poly_u_step` from `src/lean/MobiusLadderKPowerCore.lean` (`ARR-2026-3FRAF1JZN79X0TCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean#L153-L167

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem MobiusLadderKPowerCore.poly_u_step (h p : Int) :
    6 * ((h + 2 * p) * (h + p)) - h * p = (3 * h + 4 * p) * (2 * h + 3 * p) := by sorry
