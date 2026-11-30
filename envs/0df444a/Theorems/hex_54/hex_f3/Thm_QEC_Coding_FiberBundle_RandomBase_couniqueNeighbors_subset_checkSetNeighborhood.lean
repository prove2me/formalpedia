-- Prove2me | Theorems.hex_54.hex_f3.Thm_QEC_Coding_FiberBundle_RandomBase_couniqueNeighbors_subset_checkSetNeighborhood
-- name    : QEC.Coding.FiberBundle.RandomBase.couniqueNeighbors_subset_checkSetNeighborhood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:10:52.738763+00:00
-- url     : https://prove2.me/theorems/54f395e6-e9d5-49d0-bdd8-8b8564d8a498
-- title:
--   Random Base: counique Neighbors subset check Set Neighborhood
-- statement:
--   Counique neighbors are neighbors.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/RandomBase/Expansion.lean#L87-L96
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/RandomBase/Expansion.lean#L87-L96

import Definitions.hex_1c.hex_db.Def_QEC_Coding_FiberBundle_RandomBase_Distance
import Definitions.hex_2d.hex_fd.Def_QEC_Coding_FiberBundle_RandomBase_Expansion
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle QEC.Coding.FiberBundle.RandomBase
open scoped BigOperators

theorem QEC.Coding.FiberBundle.RandomBase.couniqueNeighbors_subset_checkSetNeighborhood
    {r : Nat} (sample : Sample r)
    (S : Finset (Fin (3 * r))) :
    couniqueNeighbors sample S ⊆ checkSetNeighborhood sample S := by sorry
