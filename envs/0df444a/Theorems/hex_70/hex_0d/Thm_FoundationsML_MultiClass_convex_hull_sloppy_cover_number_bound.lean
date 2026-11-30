-- Prove2me | Theorems.hex_70.hex_0d.Thm_FoundationsML_MultiClass_convex_hull_sloppy_cover_number_bound
-- name    : FoundationsML.MultiClass.convex_hull_sloppy_cover_number_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:02:38.46536+00:00
-- url     : https://prove2.me/theorems/700d29d2-7fa1-58ab-8bef-a7f026b6edd7
-- title:
--   $\mathcal N(\mathrm{co}(\mathcal H),2\theta,2e^{-N\theta^2/2},m)\le(em/(\theta d))^{dN}$ (Schapire–Singer, App. B)
-- statement:
--   This is the covering-number estimate for the convex hull of real-valued weak hypotheses, from the proof of Theorem 8 in Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3), 1999, Appendix B (p. 39): "we have thus shown that $\mathcal N(\mathrm{co}(\mathcal H),2\theta,2e^{-N\theta^2/2},m)\le(em/(\theta d))^{dN}$."
--
--   **Setting.**
--
--   1. $\mathcal H$ is a class of $[-1,1]$-valued functions on a domain $X$.
--   2. $S=(x_1,\dots,x_m)$ is a sample, $1\le d\le m$, $0<\theta\le1$, and $N\in\mathbb N$.
--   3. $\hat{\mathcal H}\subseteq\mathcal H$ is a finite $\theta$-cover of $\mathcal H$ on $S$ (Eq. (B.2)): every $h\in\mathcal H$ has some $\hat h\in\hat{\mathcal H}$ with $|h(x_i)-\hat h(x_i)|\le\theta$ for all $i$. Its size satisfies the Haussler–Long bound
--   $$|\hat{\mathcal H}|\le\sum_{i=0}^d\binom mi\Big(\frac1\theta\Big)^i,$$
--   which holds when $\mathcal H$ has pseudodimension $d$ (Haussler and Long 1995, Lemma 13).
--
--   **Statement.** There is a finite set $\mathcal C$ of functions on the sample with
--   $$|\mathcal C|\le\Big(\frac{em}{\theta d}\Big)^{dN}$$
--   that is a $2e^{-N\theta^2/2}$-sloppy $2\theta$-cover of $\mathrm{co}(\mathcal H)$ with respect to $S$. That is, for every convex combination $f=\sum_j\alpha_jh_j$ of elements of $\mathcal H$ there is $g\in\mathcal C$ with
--   $$\Pr_{x\sim S}\big[|f(x)-g(x)|>2\theta\big]\le2e^{-N\theta^2/2}.$$
--
--   The set $\mathcal C$ consists of the unweighted averages of $N$ elements of $\hat{\mathcal H}$. Combined with the Schapire–Freund–Bartlett–Lee bound (B.1), this estimate yields the generalization-error bound of Theorem 8.
--
--   **Formalization Note.** Elements of $\mathcal C$ are recorded by their values on the sample, as vectors in $\mathbb R^m$. Convex combinations are indexed by `Fin n` for arbitrary $n$. The source's $\lfloor1/\theta\rfloor$ is replaced by the larger $1/\theta$, so the hypothesis on $|\hat{\mathcal H}|$ is weaker.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), pp. 38-39, Appendix B, proof of Theorem 8: covering-number estimate after Eq. (B.3) (Haussler-Long bound with floor(1/theta) relaxed to 1/theta)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem convex_hull_sloppy_cover_number_bound {X : Type*} (m d N : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) (S : Fin m → X)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (H : Set (X → ℝ))
    (hHb : ∀ h ∈ H, ∀ x, -1 ≤ h x ∧ h x ≤ 1) (Hc : Finset (X → ℝ)) (hHc : ↑Hc ⊆ H)
    (hcard : (Hc.card : ℝ) ≤ ∑ i ∈ range (d + 1), (m.choose i : ℝ) * (1 / θ) ^ i)
    (hcov : ∀ h ∈ H, ∃ c ∈ Hc, ∀ i, |h (S i) - c (S i)| ≤ θ) :
    ∃ C : Finset (Fin m → ℝ), (C.card : ℝ) ≤ (Real.exp 1 * m / (θ * d)) ^ (d * N) ∧
      ∀ (n : ℕ) (h : Fin n → X → ℝ) (α : Fin n → ℝ), (∀ j, h j ∈ H) → (∀ j, 0 ≤ α j) →
        ∑ j, α j = 1 → ∃ g ∈ C,
          ((univ.filter fun i => 2 * θ < |∑ j, α j * h j (S i) - g i|).card : ℝ) / m ≤
            2 * Real.exp (-(N * θ ^ 2 / 2)) := by sorry

end FoundationsML.MultiClass
