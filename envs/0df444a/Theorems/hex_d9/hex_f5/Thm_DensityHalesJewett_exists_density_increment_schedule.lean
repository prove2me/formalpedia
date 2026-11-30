-- Prove2me | Theorems.hex_d9.hex_f5.Thm_DensityHalesJewett_exists_density_increment_schedule
-- name    : DensityHalesJewett.exists_density_increment_schedule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:00:52.913139+00:00
-- url     : https://prove2.me/theorems/d9f510c2-2917-538e-a2fc-719079ceed1a
-- title:
--   Density Hales Jewett: exists density increment schedule
-- statement:
--   Choose the dimensions for a finite density-increment iteration backwards.
--
--   The last parameter cube has dimension one.  At stage `j`, the preceding dimension is large enough
--   to apply `density_increment` with density floor `δ + j * (γ k δ / 2)` and target dimension
--   `d (j + 1)`.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L198-L227
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L198-L227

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

theorem DensityHalesJewett.exists_density_increment_schedule (k R : ℕ) (δ : ℝ) :
    ∃ d : ℕ → ℕ,
      d R = 1 ∧
      (∀ j, j ≤ R → 1 ≤ d j) ∧
      ∀ j, j < R →
        incrementBound k (d (j + 1)) (δ + (j : ℝ) * (Parameters.γ k δ / 2)) ≤ d j := by sorry
