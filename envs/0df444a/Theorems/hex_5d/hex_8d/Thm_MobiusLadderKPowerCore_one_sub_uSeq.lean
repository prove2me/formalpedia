-- Prove2me | Theorems.hex_5d.hex_8d.Thm_MobiusLadderKPowerCore_one_sub_uSeq
-- name    : MobiusLadderKPowerCore.one_sub_uSeq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:23:21.764757+00:00
-- url     : https://prove2.me/theorems/5d8df2fb-e4d0-5641-add2-a00555498c5c
-- title:
--   One sub u Seq: Exact linear identity 1 - U_m = (-1)^m H_{m+1} P_{m-1} for all m >= 0
-- statement:
--   Exact linear identity 1 - U_m = (-1)^m H_{m+1} P_{m-1} for all m >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MobiusLadderKPowerCore.one_sub_uSeq` from `src/lean/MobiusLadderKPowerCore.lean` (`ARR-2026-3FRAF1JZN79X0TCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean#L231-L246

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem MobiusLadderKPowerCore.one_sub_uSeq (m : Nat) :
    1 - uSeq m = altSign m * pellLucas (m + 1) * pellShift (m + 1) := by sorry
