-- Prove2me | Theorems.hex_81.hex_ea.Thm_DensityHalesJewett_exists_density_preserving_subspace_of_le
-- name    : DensityHalesJewett.exists_density_preserving_subspace_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:01:05.635187+00:00
-- url     : https://prove2.me/theorems/81ea2762-da08-573a-a7eb-f8e9492c143b
-- title:
--   Density Hales Jewett: exists density preserving subspace of le
-- statement:
--   A coordinate fiber of any prescribed smaller dimension has relative density at least the
--   ambient density.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L289-L295
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L289-L295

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

theorem DensityHalesJewett.exists_density_preserving_subspace_of_le {k m n : ℕ} (hmn : m ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      (A.dens : ℝ) ≤ (Subspace.relativeDensity V A : ℝ) := by sorry
