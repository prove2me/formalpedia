-- Prove2me | Theorems.hex_98.hex_da.Thm_LawLocalComp_lemma_2_5_a
-- name    : LawLocalComp.lemma_2_5_a
-- status  : Proved
-- author  : @もち
-- created : 2026-12-12T18:03:29.600203+00:00
-- url     : https://prove2.me/theorems/98da762e-61ea-5c7a-8e4f-fa8436e58613
-- title:
--   Affine-gap test for convex-type functions
-- statement:
--   Let $w>0$ and let $f$ be twice differentiable on $[x_0,x_0+w]$ (derivatives taken within the interval) with $f''\ge\kappa$ there. Then for every affine function $\alpha_0+\alpha_1x$ there is a point $x\in[x_0,x_0+w]$ with $|f(x)-(\alpha_0+\alpha_1x)|\ge \kappa w^2/16$.
-- source:
--   Mahboub–Rahgoshay, Optimal Law-Local Compression for Stochastic Loads, STOC 2027 submission, Lemma 2.5(a), p.5

import Mathlib

namespace LawLocalComp
theorem lemma_2_5_a (f : ℝ → ℝ) (x₀ w κ : ℝ) (hw : 0 < w) (h1 : DifferentiableOn ℝ f (Set.Icc x₀ (x₀ + w)))
    (h2 : DifferentiableOn ℝ (derivWithin f (Set.Icc x₀ (x₀ + w))) (Set.Icc x₀ (x₀ + w)))
    (h3 : ∀ x ∈ Set.Icc x₀ (x₀ + w),
      κ ≤ derivWithin (derivWithin f (Set.Icc x₀ (x₀ + w))) (Set.Icc x₀ (x₀ + w)) x) :
    ∀ α₀ α₁ : ℝ, ∃ x ∈ Set.Icc x₀ (x₀ + w), κ * w ^ 2 / 16 ≤ |f x - (α₀ + α₁ * x)| := by sorry
end LawLocalComp
