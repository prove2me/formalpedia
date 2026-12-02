-- Prove2me | Theorems.hex_c6.hex_8a.Thm_UnitaryProducts_Paper_roundedEvolution_regulated
-- name    : UnitaryProducts.Paper.roundedEvolution_regulated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:23.502902+00:00
-- url     : https://prove2.me/theorems/c68ac294-4c1e-593a-9a5a-c5d6f8996ee9
-- title:
--   Paper: rounded Evolution regulated
-- statement:
--   The generator of `roundedEvolution` is regulated, as stated before (2.5).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L136-L139
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L136-L139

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

theorem UnitaryProducts.Paper.roundedEvolution_regulated (H : ℝ → 𝕄) {T : ℕ} (hT : 0 < T) :
    IsRegulated (fun t ↦ H (sample T (t / T))) 0 T := by sorry
