-- Prove2me | Theorems.hex_85.hex_d2.Thm_MobiusLadderKPowerCore_pellLucas_odd
-- name    : MobiusLadderKPowerCore.pellLucas_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:21:42.906398+00:00
-- url     : https://prove2.me/theorems/85d2c1b1-595b-5868-b48c-f806a900febd
-- title:
--   Pell Lucas odd: Every half Pell-Lucas number H_m is odd: H_m % 2 = 1
-- statement:
--   Every half Pell-Lucas number H_m is odd: H_m % 2 = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MobiusLadderKPowerCore.pellLucas_odd` from `src/lean/MobiusLadderKPowerCore.lean` (`ARR-2026-3FRAF1JZN79X0TCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean#L108-L116

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem MobiusLadderKPowerCore.pellLucas_odd (m : Nat) : pellLucas m % 2 = 1 := by sorry
