-- Prove2me | Theorems.hex_62.hex_38.Thm_UnitaryProducts_Paper_roundedEvolution_clock
-- name    : UnitaryProducts.Paper.roundedEvolution_clock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:07.41681+00:00
-- url     : https://prove2.me/theorems/62386d22-2c6b-5784-abd5-c79b008851a4
-- title:
--   Paper: rounded Evolution clock
-- statement:
--   The sampled and floor expressions for the rounded clock agree.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L130-L133
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L130-L133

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

theorem UnitaryProducts.Paper.roundedEvolution_clock {T : ℕ} (hT : 0 < T) (t : ℝ) :
    sample T (t / T) = (⌊t + 1 / 2⌋ : ℝ) / T := by sorry
