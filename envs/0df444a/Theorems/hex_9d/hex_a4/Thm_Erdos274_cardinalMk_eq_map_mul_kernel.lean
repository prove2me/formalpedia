-- Prove2me | Theorems.hex_9d.hex_a4.Thm_Erdos274_cardinalMk_eq_map_mul_kernel
-- name    : Erdos274.cardinalMk_eq_map_mul_kernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:09.231618+00:00
-- url     : https://prove2.me/theorems/9da4e43c-6105-4882-9d2d-fa25b6cd7271
-- title:
--   Erdos274: cardinal Mk eq map mul kernel
-- statement:
--   For a homomorphism whose kernel lies in `H`, the true cardinal of `H` is the cardinal of its image
--   times the cardinal of the kernel.  No finiteness or cardinal cancellation is used here.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L67-L81
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L67-L81

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G Q : Type u} [Group G] [Group Q]

theorem Erdos274.cardinalMk_eq_map_mul_kernel (f : G →* Q) (H : Subgroup G)
    (hker : f.ker ≤ H) :
    #H = #(H.map f) * #f.ker := by sorry
