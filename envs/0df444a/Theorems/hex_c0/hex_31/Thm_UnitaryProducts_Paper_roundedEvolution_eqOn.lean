-- Prove2me | Theorems.hex_c0.hex_31.Thm_UnitaryProducts_Paper_roundedEvolution_eqOn
-- name    : UnitaryProducts.Paper.roundedEvolution_eqOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:18:51.370563+00:00
-- url     : https://prove2.me/theorems/c031c627-0bba-5334-a27d-654207778063
-- title:
--   Paper: rounded Evolution eq On
-- statement:
--   Uniqueness identifies any rounded-clock solution on `[0,T]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L153-L161
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L153-L161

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

theorem UnitaryProducts.Paper.roundedEvolution_eqOn {H V : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H)
    (hV : IsEvolution (fun t ↦ H (sample T (t / T))) V 0 T) :
    EqOn V (roundedEvolution H T) (Icc 0 T) := by sorry
