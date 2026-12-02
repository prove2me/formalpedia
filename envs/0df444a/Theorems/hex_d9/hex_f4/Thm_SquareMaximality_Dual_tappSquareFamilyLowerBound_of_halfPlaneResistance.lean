-- Prove2me | Theorems.hex_d9.hex_f4.Thm_SquareMaximality_Dual_tappSquareFamilyLowerBound_of_halfPlaneResistance
-- name    : SquareMaximality.Dual.tappSquareFamilyLowerBound_of_halfPlaneResistance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:15:28.889205+00:00
-- url     : https://prove2.me/theorems/d9f427e9-d4f9-5833-8109-aadf7bb41c58
-- title:
--   Dual: tapp Square Family Lower Bound of half Plane Resistance
-- statement:
--   The local half-plane resistance theorem implies Tapp's graph-level
--   square-family lower bound.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L423-L496
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L423-L496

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

theorem SquareMaximality.Dual.tappSquareFamilyLowerBound_of_halfPlaneResistance
    {κ : ℝ} (hres : HalfPlaneResistanceBound κ) :
    TappSquareFamilyLowerBound κ := by sorry
