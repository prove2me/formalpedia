-- Prove2me | Theorems.hex_c2.hex_49.Thm_UnitaryProducts_PaperProof_gap_probability_to_operator
-- name    : UnitaryProducts.PaperProof.gap_probability_to_operator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:56.913299+00:00
-- url     : https://prove2.me/theorems/c249469c-191d-5efa-a843-e22ef6c97e37
-- title:
--   Paper Proof: gap probability to operator
-- statement:
--   A bound on the failure probability for every ground-space unit vector is
--   an operator-norm leakage bound. This is the inference from Guo--An's cited
--   vector estimate in the paragraph after Example 5.1; the cited estimate is an
--   explicit hypothesis, not an axiom.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L588-L624
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L588-L624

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

theorem UnitaryProducts.PaperProof.gap_probability_to_operator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P Q U : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hU : U ∈ unitary (E →L[ℂ] E)) {η : ℝ} (hη : 0 ≤ η)
    (hGA : ∀ ψ : E, ‖ψ‖ = 1 → P ψ = ψ → 1 - ‖Q (U ψ)‖ ^ 2 ≤ η ^ 2) :
    ‖(1 - Q) * U * P‖ ≤ η := by sorry
