-- Prove2me | Theorems.hex_9f.hex_a1.Thm_UnitaryProducts_PaperProof_truncBits_odd_from_sign
-- name    : UnitaryProducts.PaperProof.truncBits_odd_from_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:16.148607+00:00
-- url     : https://prove2.me/theorems/9fa1e270-828f-514d-b45c-40c209df1a22
-- title:
--   Paper Proof: trunc Bits odd from sign
-- statement:
--   Example 3.2(i): only the sign factor changes under negation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L99-L102
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L99-L102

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

theorem UnitaryProducts.PaperProof.truncBits_odd_from_sign (k : ℕ) : Function.Odd (truncBits k) := by sorry
