-- Prove2me | Theorems.hex_90.hex_c6.Thm_UnitaryProducts_PaperProof_centered_conjugation_commutator_eq_deriv
-- name    : UnitaryProducts.PaperProof.centered_conjugation_commutator_eq_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:20:51.073161+00:00
-- url     : https://prove2.me/theorems/90c69cc3-30ca-5494-af47-28306105f643
-- title:
--   Paper Proof: centered conjugation commutator eq deriv
-- statement:
--   Lemma A.3: `[Ω, Ω'σ] = -i ∂σ Ω'σ`, the identity used to check
--   the double integral for `Λ`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L126-L130
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L126-L130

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

theorem UnitaryProducts.PaperProof.centered_conjugation_commutator_eq_deriv (Ω D : 𝕄) (σ : ℝ) :
    adL Ω (evol Ω (-σ) * D * evol Ω σ) =
      -I • deriv (fun t : ℝ ↦ evol Ω (-t) * D * evol Ω t) σ := by sorry
