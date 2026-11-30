-- Prove2me | Theorems.hex_7c.hex_02.Thm_PolyaBridge_CoreMinmax_exists_core_trial_form_rayleigh_bound
-- name    : PolyaBridge.CoreMinmax.exists_core_trial_form_rayleigh_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:43.963806+00:00
-- url     : https://prove2.me/theorems/7c029ed2-283a-50dc-99d4-b93877e91dcb
-- title:
--   Core Minmax: exists core trial form rayleigh bound
-- statement:
--   The Core Minmax construction uses the exists core trial form rayleigh bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5368-L5389
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5368-L5389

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
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.CoreMinmax.exists_core_trial_form_rayleigh_bound (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (S : Submodule ℝ V) (hS : Dense (S : Set V))
    {n : ℕ} (u : Fin n → V) (hu : LinearIndependent ℝ u)
    {A C : ℝ} (hAC : A < C) (hC : 0 ≤ C)
    (hA : ∀ c : Fin n → ℝ,
      B (synthesis u c) (synthesis u c) ≤ A * ‖J (synthesis u c)‖ ^ 2) :
    ∃ W : Submodule ℝ V, W ≤ S ∧ Module.finrank ℝ W = n ∧
      ∀ x ∈ W, formRayleigh B J x ≤ ENNReal.ofReal C := by sorry
