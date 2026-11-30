-- Prove2me | Theorems.hex_a8.hex_4b.Thm_Auto_aux_measurable_prismPullback
-- name    : Auto.aux_measurable_prismPullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:50:58.679047+00:00
-- url     : https://prove2.me/theorems/a84b4348-e7de-5460-a49e-e1071168c2b3
-- title:
--   Auto: aux measurable prism Pullback
-- statement:
--   Joint measurability of the prism pullback in its affine parameters and its
--   Euclidean input.  It is needed to form the measure-preserving skew product
--   used when proving integrability of prism-form integrands.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1664-L1710
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1664-L1710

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

theorem Auto.aux_measurable_prismPullback (n k : ℕ) (hkn : k ≤ n) (h : Fin k → Fin 2)
    (i : Fin (n - k + 1)) :
    Measurable (Function.uncurry
      (fun p : RealVector k × ℝ => aux_prismPullback n k hkn h i p.1 p.2)) := by sorry
