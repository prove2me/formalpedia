-- Prove2me | Theorems.hex_d4.hex_4a.Thm_UnitaryProducts_PaperProof_gap_projection_probability
-- name    : UnitaryProducts.PaperProof.gap_projection_probability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:51.06995+00:00
-- url     : https://prove2.me/theorems/d44a8387-2e80-5245-a0d1-6d8ade1800a0
-- title:
--   Paper Proof: gap projection probability
-- statement:
--   Orthogonal projection decomposes the squared norm into success probability
--   and leakage probability, as used after Example 5.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L574-L582
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L574-L582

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

theorem UnitaryProducts.PaperProof.gap_projection_probability {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Q : E →L[ℂ] E}
    (hQ : IsStarProjection Q) (v : E) :
    ‖(1 - Q) v‖ ^ 2 = ‖v‖ ^ 2 - ‖Q v‖ ^ 2 := by sorry
