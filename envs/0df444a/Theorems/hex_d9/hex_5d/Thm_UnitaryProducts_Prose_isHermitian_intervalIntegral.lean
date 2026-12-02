-- Prove2me | Theorems.hex_d9.hex_5d.Thm_UnitaryProducts_Prose_isHermitian_intervalIntegral
-- name    : UnitaryProducts.Prose.isHermitian_intervalIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:41.917585+00:00
-- url     : https://prove2.me/theorems/d95db83d-d0b2-575d-827f-0d051dbf20d4
-- title:
--   Prose: is Hermitian interval Integral
-- statement:
--   The integral of Hermitian matrices is Hermitian.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L83-L91
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L83-L91

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.isHermitian_intervalIntegral {K : ℝ → 𝕄} {a b : ℝ}
    (hi : IntervalIntegrable K volume a b)
    (hh : ∀ t ∈ uIcc a b, (K t).IsHermitian) :
    (∫ t in a..b, K t).IsHermitian := by sorry
