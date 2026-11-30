-- Prove2me | Theorems.hex_c8.hex_84.Thm_re_inner_blockSum
-- name    : re_inner_blockSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:01.779416+00:00
-- url     : https://prove2.me/theorems/c884c7ca-ca6f-516e-8dcb-f853046520c6
-- title:
--   re inner block Sum: re inner block Sum
-- statement:
--   The quadratic form of `D` on a block on which `D` is diagonal.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4255-L4265
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4255-L4265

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
omit [FiniteDimensional ℂ F]

theorem re_inner_blockSum {ι : Type*} [Fintype ι] [DecidableEq ι] (u : OrthonormalBasis ι ℂ F)
    (D : F →L[ℂ] F) (Z : Finset ι) (c : ι → ℂ)
    (hoff : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ⟪u i, D (u j)⟫_ℂ = 0) :
    RCLike.re ⟪∑ i ∈ Z, c i • u i, D (∑ i ∈ Z, c i • u i)⟫_ℂ =
      ∑ i ∈ Z, ‖c i‖ ^ 2 * RCLike.re ⟪u i, D (u i)⟫_ℂ := by sorry
