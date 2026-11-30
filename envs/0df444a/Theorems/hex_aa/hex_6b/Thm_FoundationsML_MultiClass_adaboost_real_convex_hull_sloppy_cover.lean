-- Prove2me | Theorems.hex_aa.hex_6b.Thm_FoundationsML_MultiClass_adaboost_real_convex_hull_sloppy_cover
-- name    : FoundationsML.MultiClass.adaboost_real_convex_hull_sloppy_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:46:46.892521+00:00
-- url     : https://prove2.me/theorems/aa6b8dc1-48ab-5f1c-8546-69fc2ce8ca33
-- title:
--   Sloppy $2\theta$-cover of the convex hull by $N$-averages (Schapire–Singer, App. B)
-- statement:
--   This is the sloppy-cover construction for convex combinations of real-valued weak hypotheses, from Appendix B (*Bounding the Generalization Error*) of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3), 1999. It is the step of the proof of Theorem 8 that combines Eqs. (B.2)–(B.3) with the Chernoff bound to show that unweighted averages $\hat{\mathcal C}_N$ form a $2e^{-N\theta^2/2}$-sloppy $2\theta$-cover of $\mathrm{co}(\mathcal H)$.
--
--   **Setting.**
--
--   1. $S=(x_1,\dots,x_m)$ is a sample of $m$ points of a domain $X$, and $\theta>0$.
--   2. $f=\sum_j\alpha_jh_j$ is a convex combination ($\alpha_j\ge0$, $\sum_j\alpha_j=1$) of finitely many real-valued functions $h_j$ on $X$.
--   3. $\hat{\mathcal H}=\{\hat h_c\}$ is a finite family of $[-1,1]$-valued functions that $\theta$-covers each $h_j$ on $S$ (Eq. (B.2)): for every $j$ there is $c$ with $|h_j(x_i)-\hat h_c(x_i)|\le\theta$ for all $i$.
--
--   **Statement.** For every $N\in\mathbb N$ there are $\hat h_{c_1},\dots,\hat h_{c_N}\in\hat{\mathcal H}$ such that the average $g=\frac1N\sum_{k=1}^N\hat h_{c_k}$ satisfies
--   $$
--   \Pr_{x\sim S}\big[\,|f(x)-g(x)|>2\theta\,\big]=\frac{\#\{i:\ |f(x_i)-g(x_i)|>2\theta\}}{m}\le2e^{-N\theta^2/2}.
--   $$
--
--   In the terminology of the paper, the set $\hat{\mathcal C}_N$ of unweighted averages of $N$ elements of $\hat{\mathcal H}$, which has at most $|\hat{\mathcal H}|^N$ elements, is a $2e^{-N\theta^2/2}$-sloppy $2\theta$-cover of the convex hull with respect to $S$. Together with the Haussler–Long bound on $|\hat{\mathcal H}|$, this gives the covering-number estimate $\mathcal N(\mathrm{co}(\mathcal H),2\theta,2e^{-N\theta^2/2},m)\le(em/(\theta d))^{dN}$ used in Theorem 8.
--
--   **Formalization Note.** The convex combination is indexed by a finite type $J$, and the cover by a finite type $M$. For $N=0$ the average is read as $0$ and the bound is trivial. The empirical probability is the fraction of indices $i\in\{1,\dots,m\}$, with $0/0=0$.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), pp. 37-39, Appendix B, proof of Theorem 8: Eqs. (B.2)-(B.3) and the Chernoff step showing that C_N is a 2e^{-N theta^2/2}-sloppy 2theta-cover of co(H)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_real_convex_hull_sloppy_cover {X J M : Type*} [Fintype J] [Fintype M] (m N : ℕ) (S : Fin m → X)
    (θ : ℝ) (hθ : 0 < θ) (h : J → X → ℝ) (α : J → ℝ) (hα0 : ∀ j, 0 ≤ α j)
    (hα1 : ∑ j, α j = 1) (hc : M → X → ℝ) (hcb : ∀ c x, -1 ≤ hc c x ∧ hc c x ≤ 1)
    (hcov : ∀ j, ∃ c, ∀ i, |h j (S i) - hc c (S i)| ≤ θ) :
    ∃ v : Fin N → M,
      ((univ.filter fun i => 2 * θ <
          |∑ j, α j * h j (S i) - (1 / (N : ℝ)) * ∑ k, hc (v k) (S i)|).card : ℝ) / m ≤
        2 * Real.exp (-(N * θ ^ 2 / 2)) := by sorry

end FoundationsML.MultiClass
