-- Prove2me | Theorems.hex_cb.hex_be.Thm_DirichletBridge_inner_restrictL2_eq_of_compl_zero
-- name    : DirichletBridge.inner_restrictL2_eq_of_compl_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:58:05.366876+00:00
-- url     : https://prove2.me/theorems/cbbec0ce-a0fd-4c16-99e8-d608412447db
-- title:
--   Dirichlet Bridge: inner restrict L2 eq of compl zero
-- statement:
--   The Dirichlet Bridge construction uses the inner restrict L2 eq of compl zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4438-L4447
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4438-L4447

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace

theorem DirichletBridge.inner_restrictL2_eq_of_compl_zero (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (f g : RealL2) (hf : restrictL2 Ωᶜ f = 0) (hg : restrictL2 Ωᶜ g = 0) :
    ⟪restrictL2 Ω f, restrictL2 Ω g⟫_ℝ = ⟪f, g⟫_ℝ := by sorry
