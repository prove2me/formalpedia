-- Prove2me | Theorems.hex_7c.hex_b8.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_commutator_telescope
-- name    : UnitaryProducts.PaperProof.cubicPowDerivative_commutator_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:05.76986+00:00
-- url     : https://prove2.me/theorems/7cb8d011-a88b-5685-ac88-b1ab9a95aed4
-- title:
--   Paper Proof: cubic Pow Derivative commutator telescope
-- statement:
--   The two surviving terms in the finite Jacobi telescope in Lemma A.3.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L66-L70
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L66-L70

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.cubicPowDerivative_commutator_telescope (Ω B D : 𝕄) (n : ℕ) :
    cubicPowDerivative (adL Ω) (adL (adL Ω B)) n D =
      (adL Ω ^ n) (adL B D) - adL B ((adL Ω ^ n) D) := by sorry
