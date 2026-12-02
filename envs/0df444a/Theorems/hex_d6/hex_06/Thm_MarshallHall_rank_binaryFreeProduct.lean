-- Prove2me | Theorems.hex_d6.hex_06.Thm_MarshallHall_rank_binaryFreeProduct
-- name    : MarshallHall.rank_binaryFreeProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:15.108993+00:00
-- url     : https://prove2.me/theorems/d6064a6f-1f81-5f24-ade1-e8583747c038
-- title:
--   Marshall Hall: rank binary Free Product
-- statement:
--   Binary Grushko--Neumann for finite-rank free groups.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Grushko.lean#L227-L232
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Grushko.lean#L227-L232

import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall

theorem MarshallHall.rank_binaryFreeProduct {α β : Type u} [Fintype α] [Fintype β] :
    Group.rank (BinaryFreeProduct α β) = Fintype.card α + Fintype.card β := by sorry
