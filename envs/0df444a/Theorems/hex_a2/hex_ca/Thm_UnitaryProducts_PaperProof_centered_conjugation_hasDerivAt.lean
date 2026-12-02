-- Prove2me | Theorems.hex_a2.hex_ca.Thm_UnitaryProducts_PaperProof_centered_conjugation_hasDerivAt
-- name    : UnitaryProducts.PaperProof.centered_conjugation_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:20:24.36548+00:00
-- url     : https://prove2.me/theorems/a2ca2e54-21f7-53f8-a200-63fa29980fc6
-- title:
--   Paper Proof: centered conjugation has Deriv At
-- statement:
--   Lemma A.3: the conjugated derivative satisfies
--   `∂σ Ω'σ = i[Ω, Ω'σ]`, equivalently the commutator is `-i` times that derivative.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L101-L122
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L101-L122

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

theorem UnitaryProducts.PaperProof.centered_conjugation_hasDerivAt (Ω D : 𝕄) (σ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ evol Ω (-t) * D * evol Ω t)
      (I • adL Ω (evol Ω (-σ) * D * evol Ω σ)) σ := by sorry
