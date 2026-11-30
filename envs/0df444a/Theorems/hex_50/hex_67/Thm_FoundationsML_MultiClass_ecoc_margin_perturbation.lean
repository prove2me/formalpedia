-- Prove2me | Theorems.hex_50.hex_67.Thm_FoundationsML_MultiClass_ecoc_margin_perturbation
-- name    : FoundationsML.MultiClass.ecoc_margin_perturbation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:43:07.306051+00:00
-- url     : https://prove2.me/theorems/50679911-0a0b-4499-9157-06ec73c8ee5e
-- title:
--   Margin stability under perturbation and rescaling (Allwein–Schapire–Singer Lemma 5)
-- statement:
--   This is Lemma 5 of Allwein, Schapire and Singer (2000). It is the approximation step in the proof of their margin-based generalization bound for loss-based decoding (Theorem 3).
--
--   **Setting.**
--   1. $\mathcal Y$ is a finite label set with at least two labels.
--   2. $M:\mathcal Y\times\{1,\dots,\ell\}\to[-1,1]$ is a coding matrix with $\ell\ge1$ columns.
--   3. For a fixed instance $x$, $f(x,\cdot)$ and $g(x,\cdot)$ are real prediction vectors with $|g(x,s)|\le1$. In the paper $g\in C_N$ is an average of $N$ base classifiers.
--   4. $\varepsilon\ge0$, and $|f(x,s)-g(x,s)|\le\varepsilon$ for every column $s$.
--
--   For a scale $\eta>0$, the vote for label $r$ and the margin of the labeled example $(x,y)$ are
--   $$\nu(f,\eta,x,r)=-\frac1\eta\ln\Big(\frac1\ell\sum_{s}e^{-\eta M(r,s)f(x,s)}\Big),\qquad M_{f,\eta}(x,y)=\tfrac12\Big(\nu(f,\eta,x,y)-\max_{r\ne y}\nu(f,\eta,x,r)\Big).$$
--
--   Let $\eta>0$, and let $\hat\eta>0$ be as in Lemma 4. That is, for all rows $m\in[-1,1]^\ell$ and all vectors $u\in[-1,1]^\ell$,
--   $$\Big|\frac1\eta\ln\Big(\frac1\ell\sum_s e^{-\eta m_su_s}\Big)-\frac1{\hat\eta}\ln\Big(\frac1\ell\sum_s e^{-\hat\eta m_su_s}\Big)\Big|\le\varepsilon.$$
--
--   **Statement.** For every label $y$,
--   $$\big|M_{f,\eta}(x,y)-M_{g,\hat\eta}(x,y)\big|\le2\varepsilon.$$
--
--   Combined with Lemma 4, this shows that the margins of the infinite family $\{M_{f,\eta}\}$ are uniformly approximated by margins built from finitely many averaged classifiers and finitely many scales. This is the covering step of the margin bound.
--
--   **Formalization Note.** The instance $x$ is fixed, so $f(x,\cdot)$ and $g(x,\cdot)$ are vectors indexed by the $\ell$ columns. The Lemma 4 property of $\hat\eta$ is taken as the hypothesis `h4`, and the maximum over $r\neq y$ is a `Finset.sup'`.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 5, Lemma 5, p. 129 (margin defined p. 126)

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_margin_perturbation {Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] (ℓ : ℕ) (hℓ : 0 < ℓ)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1)
    (f g : Fin ℓ → ℝ) (hg : ∀ s, |g s| ≤ 1) (ε : ℝ) (hfg : ∀ s, |f s - g s| ≤ ε)
    (η η' : ℝ) (hη : 0 < η) (hη' : 0 < η')
    (h4 : ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
      |(-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * fx s))))) -
        (-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (Mr s * fx s)))))| ≤ ε)
    (y : Y) :
    |(1 / 2) * ((-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M y s * f s))))) -
        (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
          (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s)))))) -
      (1 / 2) * ((-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (M y s * g s))))) -
        (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
          (fun r => -(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-(η' * (M r s * g s))))))| ≤ 2 * ε := by sorry

end FoundationsML.MultiClass
