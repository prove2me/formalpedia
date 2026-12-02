-- Prove2me | Theorems.hex_a5.hex_80.Thm_UnitaryProducts_Paper_evolution_eqOn
-- name    : UnitaryProducts.Paper.evolution_eqOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:18:07.033576+00:00
-- url     : https://prove2.me/theorems/a580d02e-b8fd-58ba-812b-894c7ed1b178
-- title:
--   Paper: evolution eq On
-- statement:
--   Section 2 uniqueness identifies any solution with `evolution` on `[0,T]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L116-L122
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L116-L122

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

theorem UnitaryProducts.Paper.evolution_eqOn {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H) (hr : IsRegulated H 0 1)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    EqOn U (evolution H T) (Icc 0 T) := by sorry
