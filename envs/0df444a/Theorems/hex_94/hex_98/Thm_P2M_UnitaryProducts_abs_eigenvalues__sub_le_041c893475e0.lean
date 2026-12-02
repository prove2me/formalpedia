-- Prove2me | Theorems.hex_94.hex_98.Thm_P2M_UnitaryProducts_abs_eigenvalues__sub_le_041c893475e0
-- name    : P2M_UnitaryProducts_abs_eigenvalues__sub_le_041c893475e0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:13:36.425498+00:00
-- url     : https://prove2.me/theorems/94985b77-aadf-5b39-804f-3cec52594fac
-- title:
--   P2 M Unitary Products abs eigenvalues  sub le 041c893475e0: P2 M Unitary Products abs eigenvalues  sub le 041c893475e0
-- statement:
--   **Weyl's inequality.**  For Hermitian `A`, `B` with eigenvalues sorted in decreasing order,
--   `|λ_k(A) − λ_k(B)| ≤ ‖A − B‖`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L137-L141
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L137-L141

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

theorem P2M_UnitaryProducts_abs_eigenvalues__sub_le_041c893475e0 {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card (Fin d))) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ‖A - B‖ := by sorry

alias «UnitaryProducts».«abs_eigenvalues₀_sub_le» := P2M_UnitaryProducts_abs_eigenvalues__sub_le_041c893475e0
