-- Prove2me | Theorems.hex_64.hex_82.Thm_Auto_aux_orthogonalDecay_from_domination
-- name    : Auto.aux_orthogonalDecay_from_domination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:01:03.265231+00:00
-- url     : https://prove2.me/theorems/648265c2-c28f-4028-b8b9-74434c995bd7
-- title:
--   Auto: aux orthogonal Decay from domination
-- statement:
--   For source label `Auto.orthogonalDecay` and public theorem
--    `orthogonalDecay`, this turns
--   one of the two scalar coordinate dominations into the required two-bump bound.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7293-L7381
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7293-L7381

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

theorem Auto.aux_orthogonalDecay_from_domination {A n₀ n₁ s₀ s₁ u₀ u₁ p₀ p₁ : ℝ}
    (hA : 0 < A) (hAone : 1 ≤ A) (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hdom : |p₀| ≤ A * |u₁| ∨ |p₁| ≤ A * |u₀|) :
    scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ u₁ ≤
      max (Real.rpow A n₀) (Real.rpow A n₁) *
        (scaledBracketBumpReal n₀ s₀ u₀ * scaledBracketBumpReal n₁ s₁ p₀ +
          scaledBracketBumpReal n₀ s₀ p₁ * scaledBracketBumpReal n₁ s₁ u₁) := by sorry
