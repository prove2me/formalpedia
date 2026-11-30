-- Prove2me | Theorems.hex_9e.hex_55.Thm_PolyaBridge_CoreMinmax_core_formMinmax_le_of_trial_energy_bound
-- name    : PolyaBridge.CoreMinmax.core_formMinmax_le_of_trial_energy_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:56.517642+00:00
-- url     : https://prove2.me/theorems/9e55b46e-d48c-5197-a996-790520cd1971
-- title:
--   Core Minmax: core form Minmax le of trial energy bound
-- statement:
--   The Core Minmax construction uses the core form Minmax le of trial energy bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5391-L5406
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5391-L5406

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

theorem PolyaBridge.CoreMinmax.core_formMinmax_le_of_trial_energy_bound (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (S : Submodule ℝ V) (hS : Dense (S : Set V))
    {n : ℕ} (u : Fin n → V) (hu : LinearIndependent ℝ u)
    {A C : ℝ} (hAC : A < C) (hC : 0 ≤ C)
    (hA : ∀ c : Fin n → ℝ,
      B (synthesis u c) (synthesis u c) ≤ A * ‖J (synthesis u c)‖ ^ 2) :
    formMinmaxOn B J S n ≤ ENNReal.ofReal C := by sorry
