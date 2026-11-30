-- Prove2me | Theorems.hex_6f.hex_5f.Thm_hasDerivWithinAt_eigenvalues
-- name    : hasDerivWithinAt_eigenvalues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:17.782243+00:00
-- url     : https://prove2.me/theorems/6f5f8744-9c74-520a-bbca-b986c91354be
-- title:
--   has Deriv Within At eigenvalues: has Deriv Within At eigenvalues
-- statement:
--   **First-order perturbation of sorted eigenvalues.** If `T(t)` is a family of symmetric
--   operators with right derivative `D` at `t₀` and `u` is an eigenbasis of `T(t₀)` adapted to `D`
--   (as produced by `exists_adapted_eigenbasis`), then the `k`-th sorted eigenvalue of `T(t)` has
--   right derivative `re ⟪u k, D (u k)⟫` at `t₀`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4417-L4506
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4417-L4506

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}

theorem hasDerivWithinAt_eigenvalues {T : ℝ → F →L[ℂ] F}
    (hT : ∀ t, (T t : F →ₗ[ℂ] F).IsSymmetric) {D : F →L[ℂ] F} {t₀ : ℝ}
    (hder : HasDerivWithinAt T D (Ici t₀) t₀) (hn : finrank ℂ F = n)
    (u : OrthonormalBasis (Fin n) ℂ F)
    (hu1 : ∀ k, T t₀ (u k) = ((hT t₀).eigenvalues hn k : ℂ) • u k)
    (hu2 : ∀ j k, (hT t₀).eigenvalues hn j = (hT t₀).eigenvalues hn k → j ≠ k →
      ⟪u j, D (u k)⟫_ℂ = 0)
    (hu3 : ∀ j k, (hT t₀).eigenvalues hn j = (hT t₀).eigenvalues hn k → j ≤ k →
      RCLike.re ⟪u k, D (u k)⟫_ℂ ≤ RCLike.re ⟪u j, D (u j)⟫_ℂ) (k : Fin n) :
    HasDerivWithinAt (fun t => (hT t).eigenvalues hn k) (RCLike.re ⟪u k, D (u k)⟫_ℂ)
      (Ici t₀) t₀ := by sorry
