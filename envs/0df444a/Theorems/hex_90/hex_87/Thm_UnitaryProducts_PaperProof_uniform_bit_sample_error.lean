-- Prove2me | Theorems.hex_90.hex_87.Thm_UnitaryProducts_PaperProof_uniform_bit_sample_error
-- name    : UnitaryProducts.PaperProof.uniform_bit_sample_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:23.258156+00:00
-- url     : https://prove2.me/theorems/90876823-1b2d-5acd-a719-c7ad116321ab
-- title:
--   Paper Proof: uniform bit sample error
-- statement:
--   Example 3.2 on the complete sample grid. The sparsity bound is on the error
--   matrix at each sample; it is exactly the parameter `σ_k` in the bit estimate.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformTruncation.lean#L58-L68
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformTruncation.lean#L58-L68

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

theorem UnitaryProducts.PaperProof.uniform_bit_sample_error {H : ℝ → 𝕄} {N : ℕ}
    (hH : IsTimeDepHamiltonian H) (k σ : ℕ)
    (hs : ∀ j : Fin (N + 1), RowSparse σ
      (H ((j : ℝ) / N) - scalarEntryMap (truncBits k) (H ((j : ℝ) / N)))) :
    (⨆ j : Fin (N + 1),
      ‖H ((j : ℝ) / N) - scalarEntryMap (truncBits k) (H ((j : ℝ) / N))‖) ≤
      Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ := by sorry
