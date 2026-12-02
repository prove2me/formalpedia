-- Prove2me | Theorems.hex_97.hex_48.Thm_UnitaryProducts_Paper_roundedEvolution_endpoint
-- name    : UnitaryProducts.Paper.roundedEvolution_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:41.268159+00:00
-- url     : https://prove2.me/theorems/97483625-9385-5244-9ebd-74dddaacab1b
-- title:
--   Paper: rounded Evolution endpoint
-- statement:
--   Equation (2.5): the rounded evolution ends at the phased unit-step product.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L164-L173
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L164-L173

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
set_option autoImplicit true
@[expose] public section
public section
open Set Real Complex Filter
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.roundedEvolution_endpoint {H : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H) :
    roundedEvolution H T T = UnitaryProducts.evol (H 1) (1 / 2) *
      (unitProduct H T).1 * UnitaryProducts.evol (H 0) (-(1 / 2)) := by sorry
