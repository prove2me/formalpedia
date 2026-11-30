-- Prove2me | Theorems.hex_bb.hex_1a.Thm_PolyaBridge_CoreMinmax_core_formMinmax_le_trialSup
-- name    : PolyaBridge.CoreMinmax.core_formMinmax_le_trialSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:35.256224+00:00
-- url     : https://prove2.me/theorems/bb1aefd6-e1e3-4571-b043-6f24e2f9ed8f
-- title:
--   Core Minmax: core form Minmax le trial Sup
-- statement:
--   The core min-max is bounded by the Rayleigh supremum of any finite-dimensional
--   trial space. The finite bound case is obtained by approximation and order density;
--   an infinite trial supremum needs no approximation.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5435-L5477
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5435-L5477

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

theorem PolyaBridge.CoreMinmax.core_formMinmax_le_trialSup (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (S : Submodule ℝ V) (hS : Dense (S : Set V))
    {j : ℕ} (hj : 0 < j) (W : Submodule ℝ V) (hWdim : Module.finrank ℝ W = j) :
    formMinmaxOn B J S j ≤ formTrialSup B J W := by sorry
