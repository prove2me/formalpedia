-- Prove2me | Theorems.hex_8d.hex_27.Thm_PolyaBridge_CoreMinmax_formRayleigh_le_of_energy_bound
-- name    : PolyaBridge.CoreMinmax.formRayleigh_le_of_energy_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:11:13.926768+00:00
-- url     : https://prove2.me/theorems/8d27ee4b-e377-47fd-88de-0e9c506c1ae5
-- title:
--   Core Minmax: form Rayleigh le of energy bound
-- statement:
--   The Core Minmax construction uses the form Rayleigh le of energy bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5360-L5366
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5360-L5366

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

theorem PolyaBridge.CoreMinmax.formRayleigh_le_of_energy_bound (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) {v : V} {C : ℝ} (hC : 0 ≤ C)
    (hBound : B v v ≤ C * ‖J v‖ ^ 2) :
    formRayleigh B J v ≤ ENNReal.ofReal C := by sorry
