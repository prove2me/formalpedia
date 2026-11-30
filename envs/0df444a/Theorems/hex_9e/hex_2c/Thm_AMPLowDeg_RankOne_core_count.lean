-- Prove2me | Theorems.hex_9e.hex_2c.Thm_AMPLowDeg_RankOne_core_count
-- name    : AMPLowDeg.RankOne.core_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:42.356204+00:00
-- url     : https://prove2.me/theorems/9e2c377c-fe84-5b40-ba4c-4d9b57bb1b6c
-- title:
--   Weighted count of labelled rooted cores of given excess
-- statement:
--   Fix a root $r\in[n]$ and integers $D\ge0$, $g\ge1$. Then
--
--   $$\sum_{\substack{\gamma\text{ rooted core at }r\\|\gamma|\le D,\ \tau(\gamma)=g}}n^{-|\gamma|}\le\frac{[2(D+1)]^{10g}}{n^{g}}.$$
--
--   This is the labelled form of the core count in the proof of Lemma 2.5(2), obtained by suppressing nonroot vertices of degree two.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, proof of Lemma 2.5(2), pp. 20-21

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem core_count (n D g : ℕ) (r : Fin n) (hg : 1 ≤ g) :
    ∑ γ ∈ (multiIdx n D).filter (fun γ => IsRootedCore r γ ∧ excess γ = g),
        (1 : ℝ) / (n : ℝ) ^ absIdx γ ≤
      (2 * ((D : ℝ) + 1)) ^ (10 * g) / (n : ℝ) ^ g := by sorry

end AMPLowDeg.RankOne
