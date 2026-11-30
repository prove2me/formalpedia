-- Prove2me | Theorems.hex_80.hex_fa.Thm_MemOracleLB_Optimization_T33_exposed_entropy_eq
-- name    : MemOracleLB.Optimization.T33.exposed_entropy_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:58:02.484441+00:00
-- url     : https://prove2.me/theorems/80fa3833-f1f1-5c1a-ae10-4e6cbe7aa742
-- title:
--   Exposed-row entropy equals the KL divergence of the orthogonal projection
-- statement:
--   Let $\mu$ be a probability measure on $\mathbb R^{m+1}$ and $x\ne0$. Write $x^\perp$ for the hyperplane orthogonal to $x$, $P_{x^\perp}$ for the orthogonal projection onto it, and $\gamma_{x^\perp}$ for the standard Gaussian measure of the Euclidean space $x^\perp$. With $\Pi_x$ the fixed orthonormal coordinates on $x^\perp$ given by the Householder reflection (`perpendicularCoordinates x`),
--
--   $$
--   D_{\mathrm{KL}}\bigl((\Pi_x)_\#\mu\,\|\,\gamma_m\bigr)=D_{\mathrm{KL}}\bigl((P_{x^\perp})_\#\mu\,\|\,\gamma_{x^\perp}\bigr).
--   $$
--
--   It identifies the entropy of a projected row, computed in the orthonormal coordinates used in the induction of Theorem 3.3, with the quantity controlled by the Gaussian Brascamp–Lieb inequality (Lemma 2.2).
-- source:
--   Vempala, A Nearly Quadratic Lower Bound for Linear Optimization over Convex Bodies in the Membership Oracle Model (STOC 2027 #365), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/365.pdf, proof of Theorem 3.3 and Lemma 3.6 (PDF pp.16-17); Lemma 3.4 coordinates (PDF p.14)

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.T33

theorem exposed_entropy_eq {m : ℕ} (μ : Measure (E (m + 1))) [IsProbabilityMeasure μ]
    (x : E (m + 1)) (hx : x ≠ 0) :
    gaussianEntropy (μ.map (perpendicularCoordinates x)) =
      klDiv (μ.map (ℝ ∙ x)ᗮ.orthogonalProjectionOnto) (stdGaussian (ℝ ∙ x)ᗮ) := by sorry

end MemOracleLB.Optimization.T33
