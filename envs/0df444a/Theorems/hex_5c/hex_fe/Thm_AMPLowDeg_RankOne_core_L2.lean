-- Prove2me | Theorems.hex_5c.hex_fe.Thm_AMPLowDeg_RankOne_core_L2
-- name    : AMPLowDeg.RankOne.core_L2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:36.135333+00:00
-- url     : https://prove2.me/theorems/5cfe3047-d003-5be5-a33c-0782c3bc08f3
-- title:
--   L² bound for core cumulants (general root)
-- statement:
--   Let $s>0$ with $\mathbb E[\eta_s'(H)^2]\le1$, $H=s\Theta+\sqrt sZ$. For a rooted core $\gamma$ with $|\gamma|\le D$ and excess $g=\tau(\gamma)$, and $M_D=\max\{1,\|\Theta\|_{4D+2}\}$,
--
--   $$\mathbb E[C_\gamma(H)^2]\le(D+1)^{2g}(2D+1)^{36g}2^{8g}M_D^{16g}.$$
--
--   This is Lemma 6.3 (6.7) with an arbitrary root and an arbitrary channel strength satisfying the stability bound.
--
--   **Formalization Note** The root vertex (the paper's vertex $1$) is an arbitrary `r : Fin n`; the auxiliary channel is `R = \sqrt s\,\theta+Z` at an arbitrary strength $s>0$ (the paper takes $s=q_{\mathrm{AMP}}$).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Lemma 6.3, eq. (6.7), p. 19

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem core_L2 (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n D g : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s)
    (hstab : ∫ p, (deriv (eta π s) (s * p.1 + Real.sqrt s * p.2)) ^ 2
      ∂(π.prod (gaussianReal 0 1)) ≤ 1)
    (γ : Edge n → ℕ) (hγ : IsRootedCore r γ) (hD : absIdx γ ≤ D) (hg : excess γ = g) :
    ∫ w, (Ccum π s r γ (Hfield s w)) ^ 2 ∂(chanLaw π n) ≤
      ((D : ℝ) + 1) ^ (2 * g) * (2 * (D : ℝ) + 1) ^ (36 * g) * (2 : ℝ) ^ (8 * g) *
        MD π D ^ (16 * g) := by sorry

end AMPLowDeg.RankOne
