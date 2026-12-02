-- Prove2me | Theorems.hex_53.hex_29.Thm_UnitaryProducts_PaperProof_gapInterp_sub
-- name    : UnitaryProducts.PaperProof.gapInterp_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:13.619331+00:00
-- url     : https://prove2.me/theorems/53292e13-6c74-57a9-9dde-158eba798f0f
-- title:
--   Paper Proof: gap Interp sub
-- statement:
--   The difference of affine samples is the parameter difference times `H₁-H₀`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L43-L46
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L43-L46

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

theorem UnitaryProducts.PaperProof.gapInterp_sub (H₀ H₁ : 𝕄) (x y : ℝ) :
    gapInterp H₀ H₁ x - gapInterp H₀ H₁ y = (x - y) • (H₁ - H₀) := by sorry
