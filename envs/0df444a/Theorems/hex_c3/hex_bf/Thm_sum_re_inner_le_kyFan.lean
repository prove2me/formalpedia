-- Prove2me | Theorems.hex_c3.hex_bf.Thm_sum_re_inner_le_kyFan
-- name    : sum_re_inner_le_kyFan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:00.889994+00:00
-- url     : https://prove2.me/theorems/c3bf53c9-2ee6-5e95-8468-68fdc901aed1
-- title:
--   sum re inner le ky Fan: sum re inner le ky Fan
-- statement:
--   For a positive operator, `Σ_{k ∈ J} ⟪u k, A u k⟫ ≤ Φ_{|J|}(A)` for an orthonormal family
--   `u`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2904-L2922
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2904-L2922

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sum_re_inner_le_kyFan {A : E →L[ℂ] E} (hA : ∀ x, 0 ≤ RCLike.re ⟪x, A x⟫_ℂ)
    {ι : Type*} {u : ι → E} (hu : Orthonormal ℂ u) (J : Finset ι) :
    ∑ k ∈ J, RCLike.re ⟪u k, A (u k)⟫_ℂ ≤ (kyFan J.card A).toReal := by sorry
