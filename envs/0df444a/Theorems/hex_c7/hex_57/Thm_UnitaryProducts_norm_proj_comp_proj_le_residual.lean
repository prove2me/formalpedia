-- Prove2me | Theorems.hex_c7.hex_57.Thm_UnitaryProducts_norm_proj_comp_proj_le_residual
-- name    : UnitaryProducts.norm_proj_comp_proj_le_residual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:21.092426+00:00
-- url     : https://prove2.me/theorems/c75711cc-c87b-594f-a40a-c00b6d9e751a
-- title:
--   Unitary Products: norm proj comp proj le residual
-- statement:
--   **Davis–Kahan, Sylvester form, residual numerator.**  `P` projects onto eigenvalues of `T`
--   within `c` of `m`, `Q'` onto eigenvalues of `T'` at least `c + δ` from `m`.  Then
--   `‖Q' P y‖ ≤ (‖Q' (T' - T) P‖ / δ) ‖y‖`: the perturbation `T' - T` enters only through its
--   compression between the two projectors.
--
--   The argument is the elementary shift-by-the-centre version of the proof of Bhatia's
--   Theorem VII.3.1, which the paper cites for the unnumbered Davis–Kahan estimate.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L239-L297
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L239-L297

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
set_option maxHeartbeats 800000
open Classical

theorem UnitaryProducts.norm_proj_comp_proj_le_residual
    {b b' : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))} {ev ev' : Fin d → ℝ}
    {T T' : (EuclideanSpace ℂ (Fin d)) →L[ℂ] (EuclideanSpace ℂ (Fin d))}
    (hT : IsDiag b ev T) (hT' : IsDiag b' ev' T') {S S' : Set ℝ}
    {m c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hS : ∀ i, ev i ∈ S → |ev i - m| ≤ c) (hS' : ∀ i, ev' i ∈ S' → c + δ ≤ |ev' i - m|)
    (y : (EuclideanSpace ℂ (Fin d))) :
    ‖proj b' ev' S' (proj b ev S y)‖
      ≤ ‖(proj b' ev' S').comp ((T' - T).comp (proj b ev S))‖ / δ * ‖y‖ := by sorry
