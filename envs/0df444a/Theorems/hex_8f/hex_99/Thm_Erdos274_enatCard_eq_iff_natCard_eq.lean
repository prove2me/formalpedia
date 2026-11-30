-- Prove2me | Theorems.hex_8f.hex_99.Thm_Erdos274_enatCard_eq_iff_natCard_eq
-- name    : Erdos274.enatCard_eq_iff_natCard_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:15.92656+00:00
-- url     : https://prove2.me/theorems/8f99138d-097c-4981-a31f-41d7c76921ce
-- title:
--   Erdos274: enat Card eq iff nat Card eq
-- statement:
--   For finite types, equality of extended-natural cardinals and natural cardinals agree.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L53-L55
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L53-L55

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {α β : Type u}

theorem Erdos274.enatCard_eq_iff_natCard_eq [Finite α] [Finite β] :
    ENat.card α = ENat.card β ↔ Nat.card α = Nat.card β := by sorry
