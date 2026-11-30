-- Prove2me | Theorems.hex_67.hex_53.Thm_DensityHalesJewett_binary_line_iff_ssubset
-- name    : DensityHalesJewett.binary_line_iff_ssubset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:59:18.148294+00:00
-- url     : https://prove2.me/theorems/67538881-8f9e-5948-955e-52bff06ca578
-- title:
--   Density Hales Jewett: binary line iff ssubset
-- statement:
--   Two binary words are the ordered points of a combinatorial line exactly when their supports
--   are strictly comparable.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L34-L50
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L34-L50

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett

theorem DensityHalesJewett.binary_line_iff_ssubset {ι : Type*} [Fintype ι] (x y : ι → Fin 2) :
    (∃ l : Combinatorics.Line (Fin 2) ι, l 0 = x ∧ l 1 = y) ↔
      binarySupport x ⊂ binarySupport y := by sorry
