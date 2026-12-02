-- Prove2me | Theorems.hex_50.hex_eb.Thm_UnitaryProducts_norm_one_sub_specProj_mul_specProj_le
-- name    : UnitaryProducts.norm_one_sub_specProj_mul_specProj_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:36.283832+00:00
-- url     : https://prove2.me/theorems/50ebeab7-a058-54ea-a90d-69e2483626c4
-- title:
--   Unitary Products: norm one sub spec Proj mul spec Proj le
-- statement:
--   **Davis–Kahan, Sylvester form, for spectral projectors.**  If the eigenvalues of `A` in `S` lie
--   within `c` of `m` and those of `A'` outside `S'` lie at least `c + δ` from `m`, then
--   `‖(1 - P_{S'}(A')) P_S(A)‖ ≤ ‖(1 - P_{S'}(A')) (A - A') P_S(A)‖ / δ`: the matrix form of
--   `norm_proj_comp_proj_le_residual`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L393-L403
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L393-L403

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical

theorem UnitaryProducts.norm_one_sub_specProj_mul_specProj_le {A A' : 𝕄} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) {S S' : Set ℝ} {m c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hS : ∀ i, hA.eigenvalues i ∈ S → |hA.eigenvalues i - m| ≤ c)
    (hS' : ∀ i, hA'.eigenvalues i ∈ S'ᶜ → c + δ ≤ |hA'.eigenvalues i - m|) :
    ‖(1 - specProj hA' S') * specProj hA S‖
      ≤ ‖(1 - specProj hA' S') * (A - A') * specProj hA S‖ / δ := by sorry
