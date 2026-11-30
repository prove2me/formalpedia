-- Prove2me | Theorems.hex_9d.hex_0b.Thm_Auto_aux_integral_topFiber
-- name    : Auto.aux_integral_topFiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:16:32.840824+00:00
-- url     : https://prove2.me/theorems/9d0b60f0-b6dc-5fe1-89c8-68b446f2dd2f
-- title:
--   Auto: aux integral top Fiber
-- statement:
--   The same singleton-fibre integration rule at the dependent top-prism index.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3028-L3045
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3028-L3045

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_integral_topFiber (n : ℕ) (f : ℝ → ℝ) :
    (∫ x : RealVector (n - n + 1), f (x (aux_topFiberIndex n))) = ∫ q : ℝ, f q := by sorry
