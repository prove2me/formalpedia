-- Prove2me | Theorems.hex_d2.hex_c9.Thm_dirichletEigenvalue_iUnion_directed
-- name    : dirichletEigenvalue_iUnion_directed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:14:44.839131+00:00
-- url     : https://prove2.me/theorems/d2c93792-3759-5f87-8774-464034485d7a
-- title:
--   dirichlet Eigenvalue i Union directed: dirichlet Eigenvalue i Union directed
-- statement:
--   Spectral convergence under exhaustion:
--   for a directed family of open sets `Ωs i` with union `Ω`,
--   `λ_j(Ω) = inf_i λ_j(Ωs i)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1880-L1893
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1880-L1893

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory

theorem dirichletEigenvalue_iUnion_directed {ι : Type*} [Nonempty ι]
    (Ωs : ι → Set ℂ) (hopen : ∀ i, IsOpen (Ωs i)) (hdir : Directed (· ⊆ ·) Ωs) (j : ℕ) :
    dirichletEigenvalue (⋃ i, Ωs i) j = ⨅ i, dirichletEigenvalue (Ωs i) j := by sorry
