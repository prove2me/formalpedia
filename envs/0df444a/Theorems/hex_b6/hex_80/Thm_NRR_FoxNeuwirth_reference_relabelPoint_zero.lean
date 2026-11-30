-- Prove2me | Theorems.hex_b6.hex_80.Thm_NRR_FoxNeuwirth_reference_relabelPoint_zero
-- name    : NRR.FoxNeuwirth.reference_relabelPoint_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:26:23.293337+00:00
-- url     : https://prove2.me/theorems/b68062a5-2a6f-524c-958a-cd61049ddd79
-- title:
--   Fox Neuwirth: reference relabel Point zero
-- statement:
--   The distinguished zero remains a zero after arbitrary relabeling.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L94-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L94-L99

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.reference_relabelPoint_zero
    (hp : Nat.Prime p) (sigma : Equiv.Perm (Fin p)) :
    FoxNeuwirthTopCellModelPoint.reference hp
      (relabelPoint sigma (referenceZeroRepresentative hp)) = 0 := by sorry
