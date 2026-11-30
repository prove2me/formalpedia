-- Prove2me | Theorems.hex_6c.hex_a8.Thm_Auto_aux_prismLpExponent_simplex_sum
-- name    : Auto.aux_prismLpExponent_simplex_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:31.730821+00:00
-- url     : https://prove2.me/theorems/6ca821e0-4b6e-411a-8f9a-dff6a0e07a53
-- title:
--   Auto: aux prism Lp Exponent simplex sum
-- statement:
--   The reciprocal prism exponents sum to the inverse cube cardinality.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2083-L2116
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2083-L2116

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

theorem Auto.aux_prismLpExponent_simplex_sum (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i : Fin (n - k + 1), ((aux_prismLpExponent n k hk hkn i : ℝ)⁻¹) =
      ((2 : ℝ) ^ k)⁻¹ := by sorry
