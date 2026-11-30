-- Prove2me | Theorems.hex_7f.hex_d0.Thm_Auto_aux_reduction_hzero_product_integrable
-- name    : Auto.aux_reduction_hzero_product_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:54.64545+00:00
-- url     : https://prove2.me/theorems/7fd0b048-8e10-549f-9857-c1f60755ea54
-- title:
--   Auto: aux reduction hzero product integrable
-- statement:
--   Integrability of a translated two-bump product used in height-zero bounds.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3609-L3645
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3609-L3645

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_hzero_product_integrable
    (n0 n1 s0 s1 x0 x1 : ℝ) (hn0 : 1 < n0) (hn1 : 0 ≤ n1)
    (hs0 : 0 < s0) (hs1 : 0 < s1) :
    Integrable (fun p : ℝ => scaledBracketBumpReal n0 s0 (x0 - p) *
      scaledBracketBumpReal n1 s1 (x1 - p)) := by sorry
