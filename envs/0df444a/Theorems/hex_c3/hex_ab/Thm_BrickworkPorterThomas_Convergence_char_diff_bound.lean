-- Prove2me | Theorems.hex_c3.hex_ab.Thm_BrickworkPorterThomas_Convergence_char_diff_bound
-- name    : BrickworkPorterThomas.Convergence.char_diff_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:49:38.411992+00:00
-- url     : https://prove2.me/theorems/c3ab8ace-95c8-52ef-b4c1-22f321328bab
-- title:
--   Pointwise bound on the difference of characteristic functions from matched moments
-- statement:
--   Let $\mu,\nu$ be probability measures on $\mathbb R$ supported in $[0,1]$, $k\ge 2$, $d\ge 2$, with $|m_j(\mu)-m_j(\nu)|\le d^{-k}$ and $m_j(\nu)\le j!/d^j$ for all $0\le j\le k$. Let $\hat\mu(t)=\int e^{itx}\,d\mu(x)$ denote the characteristic function. There is an absolute constant $c>0$ such that for every real $t$,
--
--   $$
--   |\hat\mu(t)-\hat\nu(t)|\le 10\exp\!\Big(-\frac{c\,k\,d^2}{d^2+t^2}\Big)+4\cdot 2^{-k}.
--   $$
--
--   The proof follows Lemma A.1 and Lemma 4.3 of the source: the truncated Laplace transform $H(s)=\int_{[0,2k/d]}e^{-sx}\,d(\mu-\nu)$ is exponentially small on the disc $|s|\le d/8$, bounded on the half plane $\operatorname{Re}s\ge -d/4$, and the Hadamard three-circle theorem, after a Möbius map of the half plane onto the unit disc, interpolates these bounds along the imaginary axis; the tails beyond $2k/d$ are controlled by Markov's inequality.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Lemma 4.3 (pp. 11–13) and Lemma A.1 (p. 22)

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem char_diff_bound : ∃ c : ℝ, 0 < c ∧
    ∀ (μ ν : Measure ℝ) (k : ℕ) (d : ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 → ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 → 2 ≤ k → 2 ≤ d →
      (∀ j ≤ k, |∫ x, x ^ j ∂μ - ∫ x, x ^ j ∂ν| ≤ (d ^ k)⁻¹) →
      (∀ j ≤ k, ∫ x, x ^ j ∂ν ≤ (j.factorial : ℝ) / d ^ j) →
      ∀ t : ℝ, ‖charFun μ t - charFun ν t‖ ≤
        10 * Real.exp (-(c * k * d ^ 2 / (d ^ 2 + t ^ 2))) + 4 * (2 : ℝ) ^ (-(k : ℝ)) := by sorry

end BrickworkPorterThomas.Convergence
