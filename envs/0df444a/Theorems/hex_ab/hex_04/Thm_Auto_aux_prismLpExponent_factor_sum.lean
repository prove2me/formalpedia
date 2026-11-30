-- Prove2me | Theorems.hex_ab.hex_04.Thm_Auto_aux_prismLpExponent_factor_sum
-- name    : Auto.aux_prismLpExponent_factor_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:49.052228+00:00
-- url     : https://prove2.me/theorems/ab04f590-942d-44ed-92ee-c163996986ad
-- title:
--   Auto: aux prism Lp Exponent factor sum
-- statement:
--   The reciprocal exponents of all prism factors sum to one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2119-L2132
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2119-L2132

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

theorem Auto.aux_prismLpExponent_factor_sum (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ hi : (Fin k → Fin 2) × Fin (n - k + 1),
      ((aux_prismLpExponent n k hk hkn hi.2 : ℝ)⁻¹) = 1 := by sorry
