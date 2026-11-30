-- Prove2me | Theorems.hex_62.hex_a3.Thm_exists_joint_eigenvector
-- name    : exists_joint_eigenvector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:46.199737+00:00
-- url     : https://prove2.me/theorems/62a39717-ebd6-5d96-95ce-a1fffb5ce86f
-- title:
--   exists joint eigenvector: exists joint eigenvector
-- statement:
--   A compact self-adjoint operator whose quadratic form takes a positive value has an
--   eigenvector with a positive eigenvalue; if it commutes with `U`, the eigenvector can be chosen
--   to be an eigenvector of `U` as well.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8361-L8520
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8361-L8520

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exists_joint_eigenvector {G U : E →L[ℂ] E} (hGc : IsCompactOperator (G : E → E))
    (hGs : IsSelfAdjoint G) (hcomm : U * G = G * U) {y₀ : E}
    (hy₀ : 0 < RCLike.re ⟪y₀, G y₀⟫_ℂ) :
    ∃ M : ℝ, 0 < M ∧ ∃ x : E, x ≠ 0 ∧ G x = (M : ℂ) • x ∧ ∃ μ : ℂ, U x = μ • x := by sorry
