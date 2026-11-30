-- Prove2me | Theorems.hex_a2.hex_6f.Thm_Auto_aux_caseOne_u0_min_product
-- name    : Auto.aux_caseOne_u0_min_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:45:13.727518+00:00
-- url     : https://prove2.me/theorems/a26f7a71-fa23-5684-b3c0-897f464917b8
-- title:
--   Auto: aux case One u0 min product
-- statement:
--   The square-root cancellation gain turns the two orientation-zero second-order
--   bracket factors into real exponent `3/2` factors.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4218-L4334
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4218-L4334

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_caseOne_u0_min_product (d : ℕ) (lam t0 t1 p w1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hscale0 : t0 / (2 * lam) ≤ Real.rpow 2 (-(d : ℝ)))
    (hscale1 : t1 / (2 * lam) ≤ Real.rpow 2 (-(d : ℝ))) :
    min 1 (lam⁻¹ * |p|) *
        scaledBracketBump 2 t0 (-w1 - p) * scaledBracketBump 2 t1 (w1 - p) ≤
      2 * Real.rpow 2 (-((d : ℝ) / 2)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by sorry
