-- Prove2me | Theorems.hex_73.hex_c3.Thm_UnitaryProducts_Prose_commute_intervalIntegral
-- name    : UnitaryProducts.Prose.commute_intervalIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:47.74159+00:00
-- url     : https://prove2.me/theorems/73c3ab5a-0f78-5595-a6d6-6edb12006dc0
-- title:
--   Prose: commute interval Integral
-- statement:
--   An integral commutes with every matrix commuting with all its integrand values.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L94-L101
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L94-L101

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

theorem UnitaryProducts.Prose.commute_intervalIntegral {K : ℝ → 𝕄} {a b : ℝ} {B : 𝕄}
    (hi : IntervalIntegrable K volume a b)
    (hc : ∀ t ∈ uIcc a b, Commute (K t) B) :
    Commute (∫ t in a..b, K t) B := by sorry
