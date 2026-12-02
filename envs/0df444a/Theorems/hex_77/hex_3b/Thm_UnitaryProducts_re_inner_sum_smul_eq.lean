-- Prove2me | Theorems.hex_77.hex_3b.Thm_UnitaryProducts_re_inner_sum_smul_eq
-- name    : UnitaryProducts.re_inner_sum_smul_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:13:06.242015+00:00
-- url     : https://prove2.me/theorems/773bb63b-e329-5874-bdaf-ee97805acaa4
-- title:
--   Unitary Products: re inner sum smul eq
-- statement:
--   The quadratic form of `T` on `∑ cᵢ wᵢ`, when `T wᵢ = μᵢ wᵢ`: `∑ μᵢ |cᵢ|²`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L51-L62
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L51-L62

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Finset Matrix Module
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
variable {ι : Type*} [Fintype ι]

theorem UnitaryProducts.re_inner_sum_smul_eq {w : ι → 𝔼} (hw : Orthonormal ℂ w) {μ : ι → ℝ} {T : 𝔼 →L[ℂ] 𝔼}
    (hT : ∀ i, T (w i) = ((μ i : ℝ) : ℂ) • w i) (c : ι → ℂ) :
    RCLike.re ⟪∑ i, c i • w i, T (∑ i, c i • w i)⟫_ℂ = ∑ i, μ i * ‖c i‖ ^ 2 := by sorry
