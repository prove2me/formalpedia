-- Prove2me | Theorems.hex_60.hex_86.Thm_NRR_zero_not_mem_positiveOrthant
-- name    : NRR.zero_not_mem_positiveOrthant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:04.02316+00:00
-- url     : https://prove2.me/theorems/608632a5-a1c0-53dc-8841-8bd322169919
-- title:
--   NRR: zero not mem positive Orthant
-- statement:
--   The NRR construction uses the zero not mem positive Orthant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L53-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L53-L56

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}

theorem NRR.zero_not_mem_positiveOrthant (hp : Nat.Prime p) :
    (0 : Fin p → ℝ) ∉ positiveOrthant p := by sorry
