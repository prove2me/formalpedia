-- Prove2me | Theorems.hex_d0.hex_7f.Thm_DensityHalesJewett_binarySupport_injective
-- name    : DensityHalesJewett.binarySupport_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:59:34.841658+00:00
-- url     : https://prove2.me/theorems/d07f3823-1ea0-56cb-a899-df3902880a78
-- title:
--   Density Hales Jewett: binary Support injective
-- statement:
--   Binary support faithfully records a binary word.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L53-L60
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L53-L60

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

theorem DensityHalesJewett.binarySupport_injective {ι : Type*} [Fintype ι] :
    Function.Injective (binarySupport : (ι → Fin 2) → Finset ι) := by sorry
