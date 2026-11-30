-- Prove2me | Theorems.hex_97.hex_d4.Thm_exists_perm_of_eigenbases
-- name    : exists_perm_of_eigenbases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:15.946128+00:00
-- url     : https://prove2.me/theorems/97d4e1c8-3554-5dde-af95-c4cbb5c736a4
-- title:
--   exists perm of eigenbases: exists perm of eigenbases
-- statement:
--   Two eigenbases of the same operator have the same eigenvalues up to a permutation.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4953-L4982
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4953-L4982

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem exists_perm_of_eigenbases {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    {n : ℕ} {V : M →ₗ[ℂ] M} (e e' : Module.Basis (Fin n) ℂ M) (z w : Fin n → ℂ)
    (he : ∀ k, V (e k) = z k • e k) (he' : ∀ k, V (e' k) = w k • e' k) :
    ∃ σ : Fin n ≃ Fin n, ∀ k, w (σ k) = z k := by sorry
