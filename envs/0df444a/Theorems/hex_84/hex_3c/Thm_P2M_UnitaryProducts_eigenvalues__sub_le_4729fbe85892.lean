-- Prove2me | Theorems.hex_84.hex_3c.Thm_P2M_UnitaryProducts_eigenvalues__sub_le_4729fbe85892
-- name    : P2M_UnitaryProducts_eigenvalues__sub_le_4729fbe85892
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:13:36.433066+00:00
-- url     : https://prove2.me/theorems/843caf37-f45f-5fd2-9653-737bd16e1ba2
-- title:
--   P2 M Unitary Products eigenvalues  sub le 4729fbe85892: P2 M Unitary Products eigenvalues  sub le 4729fbe85892
-- statement:
--   **Weyl, one side.**  `λ_k(A) − λ_k(B) ≤ ‖A − B‖` for the sorted eigenvalues.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L84-L133
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L84-L133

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

theorem P2M_UnitaryProducts_eigenvalues__sub_le_4729fbe85892 {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card (Fin d))) :
    hA.eigenvalues₀ k - hB.eigenvalues₀ k ≤ ‖A - B‖ := by sorry

alias «UnitaryProducts».«eigenvalues₀_sub_le» := P2M_UnitaryProducts_eigenvalues__sub_le_4729fbe85892
