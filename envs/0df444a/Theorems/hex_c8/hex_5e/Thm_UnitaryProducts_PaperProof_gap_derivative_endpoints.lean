-- Prove2me | Theorems.hex_c8.hex_5e.Thm_UnitaryProducts_PaperProof_gap_derivative_endpoints
-- name    : UnitaryProducts.PaperProof.gap_derivative_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:50.247475+00:00
-- url     : https://prove2.me/theorems/c85e395f-25b1-5746-af70-f32905bdbcde
-- title:
--   Paper Proof: gap derivative endpoints
-- statement:
--   The endpoint derivative identity in Example 5.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L458-L466
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L458-L466

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.gap_derivative_endpoints (D : 𝕄) {Γ u : ℝ → ℝ} {p cp : ℝ}
    (hcp : 0 ≤ cp) (hΓ0 : 0 ≤ Γ 0) (hΓ1 : 0 ≤ Γ 1)
    (hu0 : u 0 = 0) (hu1 : u 1 = 1) :
    ‖(cp * Γ (u 0) ^ p) • D‖ + ‖(cp * Γ (u 1) ^ p) • D‖ =
      cp * ‖D‖ * (Γ 0 ^ p + Γ 1 ^ p) := by sorry
