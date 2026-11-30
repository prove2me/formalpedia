-- Prove2me | Theorems.hex_5d.hex_8e.Thm_NRR_zero_not_mem_negativeOrthant
-- name    : NRR.zero_not_mem_negativeOrthant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:17:47.179842+00:00
-- url     : https://prove2.me/theorems/5d8e3ea5-e32e-572e-ab8e-7e2b4d157835
-- title:
--   NRR: zero not mem negative Orthant
-- statement:
--   The NRR construction uses the zero not mem negative Orthant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L48-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L48-L51

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}

theorem NRR.zero_not_mem_negativeOrthant (hp : Nat.Prime p) :
    (0 : Fin p → ℝ) ∉ negativeOrthant p := by sorry
