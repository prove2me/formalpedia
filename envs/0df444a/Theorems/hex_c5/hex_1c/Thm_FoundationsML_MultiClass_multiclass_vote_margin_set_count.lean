-- Prove2me | Theorems.hex_c5.hex_1c.Thm_FoundationsML_MultiClass_multiclass_vote_margin_set_count
-- name    : FoundationsML.MultiClass.multiclass_vote_margin_set_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:10:55.79674+00:00
-- url     : https://prove2.me/theorems/c51c3ac7-ec7b-54c3-9fa9-496c268a5d5c
-- title:
--   Margin sets of $N$-averages cut at most $(N+1)|\mathcal T|^N$ subsets of the sample
-- statement:
--   This is the counting step for infinite base classes in the proof of Theorem 6 of Schapire, Freund, Bartlett and Lee, *Boosting the margin: a new explanation for the effectiveness of voting methods*, Annals of Statistics 26(5):1651–1686, 1998, Appendix A (*Generalization Error for Multiclass Problems*). It bounds the shatter coefficient $s(\mathcal A,m)\le(N+1)(emk/d)^{dN}$ before Sauer's lemma is applied.
--
--   **Setting.**
--
--   - $\mathcal H$ is an arbitrary (possibly infinite) set of base classifiers $h:X\times Y\to\{0,1\}$ over a finite label set $Y$ with at least two labels.
--   - $(x_1,y_1),\dots,(x_m,y_m)$ is a sample.
--   - $\mathcal T$ is a finite set of $m\times|Y|$ tables containing the trace $\big(h(x_i,\ell)\big)_{i,\ell}$ of every $h\in\mathcal H$. By Sauer's lemma one may take $|\mathcal T|\le(emk/d)^d$, where $d$ is the VC dimension.
--   - For $N\ge1$, the class $\mathcal C_N$ consists of the averages $g=\frac1N\sum_{k=1}^Nh_k$ with $h_k\in\mathcal H$. Margins are as in Eq. (13):
--   $$\operatorname{margin}(g,x,y)=g(x,y)-\max_{\ell\ne y}g(x,\ell).$$
--
--   **Statement.** There is a family $\mathcal A$ of subsets of $\{1,\dots,m\}$ with
--   $$|\mathcal A|\le(N+1)\,|\mathcal T|^N$$
--   that contains every set of the form
--   $$\{i:\ \operatorname{margin}(g,x_i,y_i)>\theta/2\},\qquad g\in\mathcal C_N,\ \theta>0.$$
--   In other words, the sets $\{(x,y):\operatorname{margin}(g,x,y)>\theta/2\}$ cut out at most $(N+1)|\mathcal T|^N$ distinct subsets of the sample.
--
--   Two observations give the bound:
--
--   1. The margin vector of $g$ on the sample depends only on the traces of $h_1,\dots,h_N$, so there are at most $|\mathcal T|^N$ of them.
--   2. Every margin lies in $\frac1N\mathbb Z\cap[-1,1]$, so as $\theta$ ranges over $(0,\infty)$ only $N+1$ distinct thresholds matter.
--
--   **Formalization Note.** The sum over $k$ runs over `Fin N`. The maximum over $\ell\ne y_i$ is `Finset.sup'` over `univ.erase (y i)`.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Annals of Statistics 26(5):1651-1686, 1998 (https://doi.org/10.1214/aos/1024691352), Appendix A, proof of Theorem 6 for infinite H: bound s(A,m) <= (N+1)(emk/d)^{dN} (preprint p. 27)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem multiclass_vote_margin_set_count {X H L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L]
    (m N : ℕ) (hN : 0 < N) (x : Fin m → X) (y : Fin m → L) (h : H → X → L → ℝ)
    (hh : ∀ η z l, h η z l = 0 ∨ h η z l = 1)
    (T : Finset (Fin m → L → ℝ)) (hT : ∀ η, (fun i l => h η (x i) l) ∈ T) :
    ∃ 𝒜 : Finset (Finset (Fin m)), 𝒜.card ≤ (N + 1) * T.card ^ N ∧
      ∀ (v : Fin N → H) (θ : ℝ), 0 < θ →
        univ.filter (fun i => θ / 2 < (1 / (N : ℝ)) * ∑ k, h (v k) (x i) (y i) -
          (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty
            (fun l => (1 / (N : ℝ)) * ∑ k, h (v k) (x i) l)) ∈ 𝒜 := by sorry

end FoundationsML.MultiClass
