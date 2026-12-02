-- Prove2me | Theorems.hex_6a.hex_9a.Thm_UnitaryProducts_Paper_generatedEvolution_eqOn
-- name    : UnitaryProducts.Paper.generatedEvolution_eqOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:17.985892+00:00
-- url     : https://prove2.me/theorems/6a9a34ff-e7a9-5fd3-a3c3-c454acc9e7fd
-- title:
--   Paper: generated Evolution eq On
-- statement:
--   Section 2: "exactly one evolution", with equality on its domain `[0,T]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L95-L100
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L95-L100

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

theorem UnitaryProducts.Paper.generatedEvolution_eqOn {G U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian) (hr : IsRegulated G 0 T)
    (hU : IsEvolution G U 0 T) : EqOn U (generatedEvolution G T) (Icc 0 T) := by sorry
