-- Prove2me | Theorems.hex_4c.hex_82.Thm_SquareMaximality_Dual_unitSquareSEVertex_coord
-- name    : SquareMaximality.Dual.unitSquareSEVertex_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:11:31.256631+00:00
-- url     : https://prove2.me/theorems/4c827a05-a584-5453-b007-e00a3d6b24ed
-- title:
--   Dual: unit Square SEVertex coord
-- statement:
--   The Dual construction uses the unit Square SEVertex coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L365-L371
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L365-L371

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.unitSquareSEVertex_coord
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    coord (unitSquareSEVertex h) = (z.1 + 1, z.2) := by sorry
