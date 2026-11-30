-- Prove2me | Theorems.hex_9c.hex_b5.Thm_DensityHalesJewett_dense_suffixes_of_uniform_fibers
-- name    : DensityHalesJewett.dense_suffixes_of_uniform_fibers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:49:15.866644+00:00
-- url     : https://prove2.me/theorems/9cb5a1c4-4e09-4ba4-a564-44dd45dbeaae
-- title:
--   Density Hales Jewett: dense suffixes of uniform fibers
-- statement:
--   Uniformly dense fibers force a positive-density set of suffixes whose restricted parameter
--   slice has density at least `δ / 4`.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/CorrelatedFibers.lean#L216-L246
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/CorrelatedFibers.lean#L216-L246

module
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
public import Mathlib.Tactic.Linarith
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett

theorem DensityHalesJewett.dense_suffixes_of_uniform_fibers {k M : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι)
    (hfibers : ∀ x,
      δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) :
    δ / 4 ≤
      ((Finset.univ.filter fun y : κ → Fin (k + 1) ↦
        δ / 4 ≤
          ((Finset.univ.filter fun x : Fin M → Fin k ↦
            Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)).dens : ℝ) := by sorry
