-- Prove2me | Theorems.hex_53.hex_b5.Thm_Auto_aux_bumpTriangleReal
-- name    : Auto.aux_bumpTriangleReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:16:42.273138+00:00
-- url     : https://prove2.me/theorems/53b51073-8ae3-531f-a7aa-bcbc133ce687
-- title:
--   Auto: aux bump Triangle Real
-- statement:
--   Source label `Auto.bump_triangle`; auxiliary for
--    `bump_triangle`, proving the scalar
--   real-exponent form before applying it to Euclidean inner products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7645-L7750
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7645-L7750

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

theorem Auto.aux_bumpTriangleReal {c₀ c₁ u v w s₀ s₁ n₀ n₁ : ℝ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hw : w = c₀ * u + c₁ * v) :
    scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ v ≤
      C_bumpTriangle c₀ c₁ n₀ n₁ *
        (scaledBracketBumpReal n₀ s₀ u * scaledBracketBumpReal n₁ s₁ w +
          scaledBracketBumpReal n₀ s₀ w * scaledBracketBumpReal n₁ s₁ v) := by sorry
