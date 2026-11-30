-- Prove2me | Theorems.hex_8e.hex_fe.Thm_DirichletBridge_complexEnergyForm_parts
-- name    : DirichletBridge.complexEnergyForm_parts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:11:20.561129+00:00
-- url     : https://prove2.me/theorems/8efec04c-f3b5-58be-85f7-7064b0fef23d
-- title:
--   Dirichlet Bridge: complex Energy Form parts
-- statement:
--   The Dirichlet Bridge construction uses the complex Energy Form parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7538-L7551
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7538-L7551

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
set_option maxHeartbeats 800000

theorem DirichletBridge.complexEnergyForm_parts (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u v : ComplexH01 Ω) :
    complexEnergyForm Ω u v =
      ((energyForm Ω (realH01Part Ω hΩ u) (realH01Part Ω hΩ v) +
        energyForm Ω (imagH01Part Ω hΩ u) (imagH01Part Ω hΩ v) : ℝ) : ℂ) +
      Complex.I * ((energyForm Ω (realH01Part Ω hΩ u) (imagH01Part Ω hΩ v) -
        energyForm Ω (imagH01Part Ω hΩ u) (realH01Part Ω hΩ v) : ℝ) : ℂ) := by sorry
