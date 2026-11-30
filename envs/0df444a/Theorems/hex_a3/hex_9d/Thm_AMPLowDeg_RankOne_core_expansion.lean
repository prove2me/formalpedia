-- Prove2me | Theorems.hex_a3.hex_9d.Thm_AMPLowDeg_RankOne_core_expansion
-- name    : AMPLowDeg.RankOne.core_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:31.997362+00:00
-- url     : https://prove2.me/theorems/a39d8e41-01a0-57a1-b546-1a20d062966b
-- title:
--   Connected-partition expansion of graph cumulants (general root)
-- statement:
--   Let $s>0$ and $\eta=\eta_s$. For every multigraph $\gamma$ on $[n]$, root $r$ and field $h$,
--
--   $$C_\gamma(h)=\sum_{\pi\ \mathrm{connected}}\ \prod_{i}\prod_{A\in\pi_i}\eta^{(|A|-1)}(h_i),$$
--
--   the sum over families $\pi=(\pi_i)$ of partitions of the tagged occurrence sets $\mathcal I_i$ whose associated multigraph is connected (p. 17). This is (6.6) of Lemma 6.2 with an arbitrary root and for every multigraph (not only cores).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Lemma 6.2, eq. (6.6), p. 18

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem core_expansion (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ) (r : Fin n) (s : ℝ)
    (hs : 0 < s) (γ : Edge n → ℕ) (h : Fin n → ℝ) :
    Ccum π s r γ h =
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
          (fun P => IsVertexHomog r P ∧ IsPartConnected P),
        ∏ i : Fin n, ∏ A ∈ P.parts.filter (fun A => A ⊆ tagSet r γ i),
          iteratedDeriv (A.card - 1) (eta π s) (h i) := by sorry

end AMPLowDeg.RankOne
