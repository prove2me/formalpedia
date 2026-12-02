-- Prove2me | Theorems.hex_7d.hex_ad.Thm_UnitaryProducts_Prose_truncBits_mem_uIcc
-- name    : UnitaryProducts.Prose.truncBits_mem_uIcc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:52.81117+00:00
-- url     : https://prove2.me/theorems/7dad9413-62f1-562b-b974-20c5ea78b09a
-- title:
--   Prose: trunc Bits mem u Icc
-- statement:
--   Section 3, proof of Example 3.2, before the real error display: the scalar error
--   is that `[x]ₖ` lies between `0` and `x`. Literal equality of signs fails when truncation
--   rounds a nonzero input to zero; see `truncBits_sign_counterexample`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L54-L60
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L54-L60

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.truncBits_mem_uIcc (k : ℕ) (x : ℝ) : truncBits k x ∈ uIcc 0 x := by sorry
