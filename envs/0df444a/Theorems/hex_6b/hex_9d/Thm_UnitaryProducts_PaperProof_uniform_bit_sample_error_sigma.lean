-- Prove2me | Theorems.hex_6b.hex_9d.Thm_UnitaryProducts_PaperProof_uniform_bit_sample_error_sigma
-- name    : UnitaryProducts.PaperProof.uniform_bit_sample_error_sigma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:25.77031+00:00
-- url     : https://prove2.me/theorems/6b9dd096-bb53-53ab-b9ba-fb868ce82493
-- title:
--   Paper Proof: uniform bit sample error sigma
-- statement:
--   Example 3.2 with the paper's literal changed-entry sparsity `σ_k`: the
--   supremum over all path times and all rows, rather than a supplied sparsity bound.
--   The error maximum includes both endpoints of the complete sample grid.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformTruncation.lean#L112-L133
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformTruncation.lean#L112-L133

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.uniform_bit_sample_error_sigma {H : ℝ → 𝕄} {N : ℕ}
    (hH : IsTimeDepHamiltonian H) (k : ℕ) :
    let σ := ⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card
    (⨆ j : Fin (N + 1),
      ‖H ((j : ℝ) / N) - scalarEntryMap (truncBits k) (H ((j : ℝ) / N))‖) ≤
      Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ := by sorry
