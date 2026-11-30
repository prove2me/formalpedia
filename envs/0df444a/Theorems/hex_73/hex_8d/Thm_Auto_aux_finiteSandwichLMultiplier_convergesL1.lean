-- Prove2me | Theorems.hex_73.hex_8d.Thm_Auto_aux_finiteSandwichLMultiplier_convergesL1
-- name    : Auto.aux_finiteSandwichLMultiplier_convergesL1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:03.877966+00:00
-- url     : https://prove2.me/theorems/738dff79-6c45-5eae-8394-774728b56ff8
-- title:
--   Auto: aux finite Sandwich LMultiplier converges L1
-- statement:
--   A finite sum over the scale index preserves the symmetric `L¹` convergence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2899-L2966
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2899-L2966

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_finiteSandwichLMultiplier_convergesL1 {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (J : ℕ) :
    Tendsto (fun N : ℕ => eLpNorm
      (mKernelMultiplierIndexPartialSum γ
        (fun ι y => ∑ j ∈ Finset.range J,
          sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y) N -
        (fun y => ∑ j ∈ Finset.range J,
          sandwichKernel γ (hMultiplier γ) i (j : ℤ) y)) 1 volume)
      atTop (nhds 0) := by sorry
