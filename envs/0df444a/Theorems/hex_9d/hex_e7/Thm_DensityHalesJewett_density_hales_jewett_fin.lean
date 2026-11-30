-- Prove2me | Theorems.hex_9d.hex_e7.Thm_DensityHalesJewett_density_hales_jewett_fin
-- name    : DensityHalesJewett.density_hales_jewett_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:01:45.435825+00:00
-- url     : https://prove2.me/theorems/9de75946-e5e0-54cd-8fe7-2fa1721db4a1
-- title:
--   Density Hales Jewett: density hales jewett fin
-- statement:
--   Density Hales--Jewett for every finite alphabet of cardinality at least two.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L399-L410
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L399-L410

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

theorem DensityHalesJewett.density_hales_jewett_fin (k : ℕ) (hk : 2 ≤ k) : HasDensityHJ k := by sorry
