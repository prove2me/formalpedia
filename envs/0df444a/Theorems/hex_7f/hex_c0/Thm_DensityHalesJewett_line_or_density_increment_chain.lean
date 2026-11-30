-- Prove2me | Theorems.hex_7f.hex_c0.Thm_DensityHalesJewett_line_or_density_increment_chain
-- name    : DensityHalesJewett.line_or_density_increment_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:01:09.237964+00:00
-- url     : https://prove2.me/theorems/7fc0f338-5dc0-5e31-874d-10b8eefa5c80
-- title:
--   Density Hales Jewett: line or density increment chain
-- statement:
--   Iterating the one-step lemma along the schedule either finds a line or reaches the last
--   scheduled subspace with the accumulated density lower bound.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L344-L373
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L344-L373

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

theorem DensityHalesJewett.line_or_density_increment_chain {k R n : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) {δ : ℝ} (hδ : 0 < δ)
    (d : ℕ → ℕ) (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R →
      incrementBound k (d (j + 1))
        (δ + (j : ℝ) * (Parameters.γ k δ / 2)) ≤ d j)
    (A : Finset (Fin n → Fin (k + 1)))
    (V₀ : Combinatorics.Subspace (Fin (d 0)) (Fin (k + 1)) (Fin n))
    (hV₀ : δ ≤ (Subspace.relativeDensity V₀ A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ V : Combinatorics.Subspace (Fin (d R)) (Fin (k + 1)) (Fin n),
        δ + (R : ℝ) * (Parameters.γ k δ / 2) ≤
          (Subspace.relativeDensity V A : ℝ) := by sorry
