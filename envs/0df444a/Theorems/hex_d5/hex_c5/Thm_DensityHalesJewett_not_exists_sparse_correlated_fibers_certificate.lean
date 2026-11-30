-- Prove2me | Theorems.hex_d5.hex_c5.Thm_DensityHalesJewett_not_exists_sparse_correlated_fibers_certificate
-- name    : DensityHalesJewett.not_exists_sparse_correlated_fibers_certificate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:48:38.585954+00:00
-- url     : https://prove2.me/theorems/d5c5db4d-4c83-5881-8717-ffcd4a5c36fe
-- title:
--   Density Hales Jewett: not exists sparse correlated fibers certificate
-- statement:
--   The uniformly sparse certificate is impossible.
--
--   Average the dense fibers over suffixes, find many suffix slices of density at least `δ / 4`, and
--   apply `hDHJ` on an embedded `Parameters.m₀ k δ`-dimensional parameter cube in each such slice.
--   Pigeonholing the resulting lines gives one line with common-suffix density at least
--   `Parameters.θ k δ`, contradicting the certificate.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/CorrelatedFibers.lean#L339-L354
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/CorrelatedFibers.lean#L339-L354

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

theorem DensityHalesJewett.not_exists_sparse_correlated_fibers_certificate {k : ℕ} (hk : 2 ≤ k)
    (hDHJ : HasDensityHJ k) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1))) :
    ¬ ∃ M : ℕ, Parameters.m₀ k δ ≤ M ∧
      ∃ W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι,
        (∀ x, δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) ∧
        ∀ l : Combinatorics.Line (Fin k) (Fin M),
          ((Finset.univ.filter fun y ↦
            ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) <
              Parameters.θ k δ := by sorry
