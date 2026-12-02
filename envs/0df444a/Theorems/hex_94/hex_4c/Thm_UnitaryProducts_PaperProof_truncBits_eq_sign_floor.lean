-- Prove2me | Theorems.hex_94.hex_4c.Thm_UnitaryProducts_PaperProof_truncBits_eq_sign_floor
-- name    : UnitaryProducts.PaperProof.truncBits_eq_sign_floor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:15.699803+00:00
-- url     : https://prove2.me/theorems/944c1ce8-1c8a-5e9c-9450-b54fd8959623
-- title:
--   Paper Proof: trunc Bits eq sign floor
-- statement:
--   Example 3.2: the floor/ceiling implementation equals the paper's sign formula.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L87-L96
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L87-L96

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

theorem UnitaryProducts.PaperProof.truncBits_eq_sign_floor (k : ℕ) (x : ℝ) :
    truncBits k x = Real.sign x * ((2 : ℝ)^k)⁻¹ *
      (⌊(2 : ℝ)^k * |x|⌋ : ℝ) := by sorry
