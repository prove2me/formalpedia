-- Prove2me | Theorems.hex_4f.hex_81.Thm_FoundationsML_MultiClass_ecoc_margin_sloppy_cover_sampling
-- name    : FoundationsML.MultiClass.ecoc_margin_sloppy_cover_sampling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:56:44.0137+00:00
-- url     : https://prove2.me/theorems/4f8116a5-5388-5b91-b05b-ce06a4cac66c
-- title:
--   Sampling step: averages of $N$ base classifiers approximate margins (Allwein et al., proof of Thm 3)
-- statement:
--   This is the sampling ("sloppy cover") step in the proof of Theorem 3 of Allwein, Schapire and Singer (2000), pp. 129–130. It shows that the margins of any convex combination of base classifiers are, on most of a fixed sample, approximated by the margins of an unweighted average of only $N$ base classifiers.
--
--   **Setting.**
--   1. $\mathcal Y$ is a finite label set with at least two labels, and $M:\mathcal Y\times\{1,\dots,\ell\}\to[-1,1]$ is a coding matrix with $\ell\ge1$ columns.
--   2. $S=((x_1,y_1),\dots,(x_m,y_m))$ is a fixed sample.
--   3. $\hat{\mathcal H}=\{\hat h_j\}_{j\in J}$ is a finite family of base classifiers with values $\hat h_j(x_i,s)\in\{-1,+1\}$.
--   4. $f=\sum_j\alpha_j\hat h_j$ is a convex combination: $\alpha_j\ge0$ and $\sum_j\alpha_j=1$.
--   5. For an index sequence $g=(j_1,\dots,j_N)$ with $N\ge1$, write $\bar g=\frac1N\sum_{k=1}^N\hat h_{j_k}\in C_N$ for the corresponding unweighted average.
--
--   Votes and margins are as in the paper:
--   $$\nu(f,\eta,x,r)=-\frac1\eta\ln\Big(\frac1\ell\sum_s e^{-\eta M(r,s)f(x,s)}\Big),\qquad M_{f,\eta}(x,y)=\tfrac12\big(\nu(f,\eta,x,y)-\max_{r\ne y}\nu(f,\eta,x,r)\big).$$
--   Let $\varepsilon,\eta>0$, and let $\hat\eta>0$ be as in Lemma 4, i.e. $|\nu(u,\eta,\cdot,r)-\nu(u,\hat\eta,\cdot,r)|\le\varepsilon$ for all rows and all prediction vectors with entries in $[-1,1]$.
--
--   **Statement.** There exists $g\in J^N$ such that
--   $$\Pr_{(x,y)\sim S}\Big[\big|M_{f,\eta}(x,y)-M_{\bar g,\hat\eta}(x,y)\big|>2\varepsilon\Big]\;\le\;2\ell\, e^{-N\varepsilon^2/2}.$$
--
--   The proof draws $N$ classifiers independently according to the weights $\alpha$ and bounds the expected fraction of bad examples. This combines Lemma 5, a union bound over the $\ell$ columns, and Hoeffding's inequality, then uses the probabilistic method. It shows that the finite family $\{M_{g,\hat\eta}: g\in C_N,\ \hat\eta\in\mathcal E_\varepsilon\}$ is a $2\ell e^{-N\varepsilon^2/2}$-sloppy $2\varepsilon$-cover of the margin functions.
--
--   **Formalization Note.** The base classifiers are indexed by a finite type `J`, and their values on the sample are `h j i s` $=\hat h_j(x_i,s)$. The empirical probability is a cardinality divided by $m$, and the Lemma 4 property of $\hat\eta$ is the hypothesis `h4`.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 5, proof of Theorem 3, pp. 129-130 (the three inequalities 'from Lemma 5, the union bound and Hoeffding's inequality' and 'there exists g in C_N such that Pr_S[|M_{f,eta} - M_{g,hat eta}| > 2 eps] <= 2 l e^{-N eps^2/2}')

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_margin_sloppy_cover_sampling {Y J : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] [Fintype J]
    {m ℓ N : ℕ} (hℓ : 0 < ℓ) (hN : 0 < N)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1) (y : Fin m → Y)
    (α : J → ℝ) (hα0 : ∀ j, 0 ≤ α j) (hα1 : ∑ j, α j = 1)
    (h : J → Fin m → Fin ℓ → ℝ) (hh : ∀ j i s, h j i s = 1 ∨ h j i s = -1)
    (ε η η' : ℝ) (hε : 0 < ε) (hη : 0 < η) (hη' : 0 < η')
    (h4 : ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
      |(-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * fx s))))) -
        (-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (Mr s * fx s)))))| ≤ ε) :
    ∃ g : Fin N → J,
      ((Finset.univ.filter fun i : Fin m => 2 * ε <
        |(1 / 2) * ((-(1 / η) * Real.log ((1 / (ℓ : ℝ)) *
              ∑ s, Real.exp (-(η * (M (y i) s * ∑ j, α j * h j i s))))) -
            (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
              (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) *
                ∑ s, Real.exp (-(η * (M r s * ∑ j, α j * h j i s)))))) -
          (1 / 2) * ((-(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
              ∑ s, Real.exp (-(η' * (M (y i) s * ((1 / (N : ℝ)) * ∑ k, h (g k) i s)))))) -
            (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
              (fun r => -(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
                ∑ s, Real.exp (-(η' * (M r s * ((1 / (N : ℝ)) * ∑ k, h (g k) i s)))))))|).card : ℝ)
        / m ≤ 2 * ℓ * Real.exp (-(N * ε ^ 2 / 2)) := by sorry

end FoundationsML.MultiClass
