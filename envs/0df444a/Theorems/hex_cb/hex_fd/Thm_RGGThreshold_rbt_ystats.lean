-- Prove2me | Theorems.hex_cb.hex_fd.Thm_RGGThreshold_rbt_ystats
-- name    : RGGThreshold.rbt_ystats
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:51:33.068867+00:00
-- url     : https://prove2.me/theorems/cbfd09f4-9fb6-51f9-a1a4-8d71606d9f0c
-- title:
--   Mean and variance of $\sum\kappa_{ij}y_i^2y_j^2$ for independent coordinates
-- statement:
--   Let $y=(y_1,\dots,y_m)$ have independent bounded coordinates $y_i\sim\nu_i$, with second moments $e_i=\mathbb E y_i^2$ and fourth moments $f_i=\mathbb E y_i^4$, and let $\kappa$ be a real $m\times m$ matrix with zero diagonal. For $Y=\sum_{i,j}\kappa_{ij}y_i^2y_j^2$,
--
--   $$\mathbb E Y=\sum_{i,j}\kappa_{ij}e_ie_j,\qquad \operatorname{Var}(Y)\le\sum_i f_i\Big(\sum_j(\kappa_{ij}+\kappa_{ji})e_j\Big)^2+\sum_{i,j}(\kappa_{ij}+\kappa_{ji})^2f_if_j .$$
--
--   This is the variance computation of Claim 8.2 of the source, written with fourth moments instead of the uniform bound on the coordinates, so that no logarithmic loss from the truncation level appears.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), proof of Claim 8.2, p.28

import Mathlib

open MeasureTheory

namespace RGGThreshold

theorem rbt_ystats (m : ℕ) (ν : Fin m → Measure ℝ) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (b : ℝ) (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ b) (κ : Fin m → Fin m → ℝ) (hκ : ∀ i, κ i i = 0) :
    ∫ y, (∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2) ∂(Measure.pi ν) =
        ∑ i, ∑ j, κ i j * (∫ y, y ^ 2 ∂(ν i)) * (∫ y, y ^ 2 ∂(ν j)) ∧
    ∫ y, (∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2 -
        ∑ i, ∑ j, κ i j * (∫ y, y ^ 2 ∂(ν i)) * (∫ y, y ^ 2 ∂(ν j))) ^ 2 ∂(Measure.pi ν) ≤
      ∑ i, (∫ y, y ^ 4 ∂(ν i)) * (∑ j, (κ i j + κ j i) * ∫ y, y ^ 2 ∂(ν j)) ^ 2 +
        ∑ i, ∑ j, (κ i j + κ j i) ^ 2 * (∫ y, y ^ 4 ∂(ν i)) * (∫ y, y ^ 4 ∂(ν j)) := by sorry

end RGGThreshold
