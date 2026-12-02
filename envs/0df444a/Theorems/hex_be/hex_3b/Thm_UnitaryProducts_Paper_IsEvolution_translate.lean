-- Prove2me | Theorems.hex_be.hex_3b.Thm_UnitaryProducts_Paper_IsEvolution_translate
-- name    : UnitaryProducts.Paper.IsEvolution.translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:33:18.410267+00:00
-- url     : https://prove2.me/theorems/be3b75d8-5b86-57dc-80b4-7aa7693dde97
-- title:
--   Is Evolution: translate
-- statement:
--   Translating the generator and evolution by the same amount translates their interval.
--   The exceptional set is translated as an image, so it remains countable.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean#L45-L55
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ShiftedEvolution.lean#L45-L55

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_57.hex_73.Def_UnitaryProducts_Prose_ShiftedEvolution
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.IsEvolution.translate {H U : ℝ → 𝕄} {a b : ℝ}
    (hU : IsEvolution H U a b) (c : ℝ) :
    IsEvolution (fun t ↦ H (t + c)) (fun t ↦ U (t + c)) (a - c) (b - c) := by sorry
