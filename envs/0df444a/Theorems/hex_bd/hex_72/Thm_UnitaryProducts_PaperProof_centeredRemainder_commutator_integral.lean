-- Prove2me | Theorems.hex_bd.hex_72.Thm_UnitaryProducts_PaperProof_centeredRemainder_commutator_integral
-- name    : UnitaryProducts.PaperProof.centeredRemainder_commutator_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:20:54.486602+00:00
-- url     : https://prove2.me/theorems/bd7266ce-8ebe-5fce-a2b1-2e4d2385f906
-- title:
--   Paper Proof: centered Remainder commutator integral
-- statement:
--   Lemma A.3, first verification line: the commutator passes through the
--   two integrals defining `Λ`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L148-L159
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L148-L159

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.centeredRemainder_commutator_integral (Ω D : 𝕄) :
    adL Ω (centeredRemainder Ω D) =
      -I • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∫ σ in (0 : ℝ)..τ, adL Ω (evol Ω (-σ) * D * evol Ω σ) := by sorry
