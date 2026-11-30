-- Prove2me | Theorems.hex_95.hex_f1.Thm_DirichletBridge_MinmaxTransport_le_of_map
-- name    : DirichletBridge.MinmaxTransport.le_of_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:07:06.653483+00:00
-- url     : https://prove2.me/theorems/95f15f72-8d3b-5c10-96d8-b06902bbc964
-- title:
--   Minmax Transport: le of map
-- statement:
--   The Minmax Transport construction uses the le of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5509-L5536
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5509-L5536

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
open DirichletBridge DirichletBridge.MinmaxTransport
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

theorem DirichletBridge.MinmaxTransport.le_of_map {S : Submodule ℝ U} {T : Submodule ℝ W}
    {R : U → ENNReal} {Q : W → ENNReal} (P : U →ₗ[ℝ] W)
    (hPT : ∀ u ∈ S, P u ∈ T)
    (hinj : ∀ u ∈ S, P u = 0 → u = 0)
    (hR : ∀ u ∈ S, u ≠ 0 → Q (P u) ≤ R u) (j : ℕ) :
    minmax T Q j ≤ minmax S R j := by sorry
