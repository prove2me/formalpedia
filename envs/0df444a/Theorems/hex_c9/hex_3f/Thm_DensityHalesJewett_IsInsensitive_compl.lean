-- Prove2me | Theorems.hex_c9.hex_3f.Thm_DensityHalesJewett_IsInsensitive_compl
-- name    : DensityHalesJewett.IsInsensitive.compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:47:24.749133+00:00
-- url     : https://prove2.me/theorems/c93f31bb-d718-5a69-bf91-407746a0b634
-- title:
--   Is Insensitive: compl
-- statement:
--   Complements preserve insensitivity.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Insensitive.lean#L96-L100
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Insensitive.lean#L96-L100

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.IsInsensitive

theorem DensityHalesJewett.IsInsensitive.compl {α ι : Type*} [Fintype (ι → α)] [DecidableEq (ι → α)]
    {i j : α} {D : Finset (ι → α)} (hD : IsInsensitive i j D) :
    IsInsensitive i j Dᶜ := by sorry
