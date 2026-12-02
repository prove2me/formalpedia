-- Prove2me | Theorems.hex_83.hex_05.Thm_UnitaryProducts_PaperProof_ex_truncation_bits
-- name    : UnitaryProducts.PaperProof.ex_truncation_bits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:02.01105+00:00
-- url     : https://prove2.me/theorems/8305263a-bbdc-5f49-9e00-0dd7fb226c2a
-- title:
--   Paper Proof: ex truncation bits
-- statement:
--   **Example 3.2** (`ex:truncation-bits`): (i) bit truncation is odd;
--   (ii) the Hermitian truncation error has the stated operator-norm bound.
--   The norm estimate holds for every matrix and every certified row-sparsity bound.
--   The paper applies it to each Hermitian path value with the global maximum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L222-L228
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L222-L228

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.ex_truncation_bits (k : ℕ) :
    Function.Odd (truncation (d := d) k).1 ∧
    (∀ (A : 𝕄) (s : ℕ), A.IsHermitian →
      UnitaryProducts.RowSparse s (A - (truncation k).2.2.1 A) →
      ‖A - (truncation k).2.2.1 A‖ ≤ Real.sqrt 2 * s * ((2 : ℝ)^k)⁻¹) := by sorry
