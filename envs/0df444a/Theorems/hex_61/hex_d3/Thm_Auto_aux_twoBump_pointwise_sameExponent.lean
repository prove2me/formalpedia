-- Prove2me | Theorems.hex_61.hex_d3.Thm_Auto_aux_twoBump_pointwise_sameExponent
-- name    : Auto.aux_twoBump_pointwise_sameExponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:42.146131+00:00
-- url     : https://prove2.me/theorems/61d32b54-8b3f-51e0-bccb-245aa6d9cce9
-- title:
--   Auto: aux two Bump pointwise same Exponent
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this is
--   the normalized same-exponent pointwise convolution majorization.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6838-L6897
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6838-L6897

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_twoBump_pointwise_sameExponent (n s₀ s₁ u v : ℝ)
    (hn : 1 < n) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₀) :
    scaledBracketBumpReal n s₀ u * scaledBracketBumpReal n s₁ v ≤
      2 ^ (n - 1) * scaledBracketBumpReal n s₀ (u + v) *
        (scaledBracketBumpReal n s₀ u + scaledBracketBumpReal n s₁ v) := by sorry
