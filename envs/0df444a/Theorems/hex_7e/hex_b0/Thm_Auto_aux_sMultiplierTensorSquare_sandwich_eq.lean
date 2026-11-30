-- Prove2me | Theorems.hex_7e.hex_b0.Thm_Auto_aux_sMultiplierTensorSquare_sandwich_eq
-- name    : Auto.aux_sMultiplierTensorSquare_sandwich_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:40:01.794133+00:00
-- url     : https://prove2.me/theorems/7eb0e7ce-8dec-45c2-b4c4-b7e0e6513458
-- title:
--   Auto: aux s Multiplier Tensor Square sandwich eq
-- statement:
--   The square-root tensor sandwich splits into its vanishing and telescoping parts.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L41-L48
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L41-L48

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

theorem Auto.aux_sMultiplierTensorSquare_sandwich_eq {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) :
    sandwichKernel γ (aux_sMultiplierTensorSquare γ) i =
      fun j y => sandwichKernel γ (hMultiplier γ) i j y +
        sandwichKernel γ (gaussianDifference γ) i j y := by sorry
