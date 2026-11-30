-- Prove2me | Theorems.hex_b4.hex_1e.Thm_FoundationsML_MultiClass_multiclass_loss_class_cover_from_scalar_cover
-- name    : FoundationsML.MultiClass.multiclass_loss_class_cover_from_scalar_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:24:35.541445+00:00
-- url     : https://prove2.me/theorems/b41e31b2-f520-572d-9db6-20152e4f2224
-- title:
--   Loss-class covers: $N(\gamma_A\varepsilon,\mathcal F_{A,K},\ell_\infty(Q_n))\le N(\varepsilon,H_A,\ell_\infty(Q_n))^K$ under Assumption 15 (Zhang, Lemma 17)
-- statement:
--   This is the covering-number reduction in the proof of Lemma 17 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 5). It transfers an empirical $\ell_\infty$ cover of a scalar function class to the multi-category loss class. This is where the factor $K$ in Zhang's entropy bound $\ln N_\infty(\gamma_A\varepsilon,\mathcal F_{A,K},n)\le K\,C_1A^2\ln(2+A/\varepsilon)\ln n/(n\varepsilon^2)$ comes from.
--
--   **Setting.** Let $\Psi_1,\dots,\Psi_K:\mathbb R^K\to\mathbb R$ satisfy Assumption 15 on $S_A=\{f\in\mathbb R^K:\sup_c|f_c|\le A\}$: whenever $f,f'\in S_A$ and $|f_k-f'_k|\le\delta$ for all $k$,
--   $$
--   |\Psi_c(f)-\Psi_c(f')|\le\gamma_A\,\delta\qquad\text{for all }c .
--   $$
--   Let $\mathcal H$ be a class of real functions on $\mathcal X$ bounded by $A$ (Zhang's $H_A$). Fix a sample $(X_1,Y_1),\dots,(X_n,Y_n)$. Suppose $D\subseteq\mathcal H$ is a finite empirical $\varepsilon$-cover: every $h\in\mathcal H$ has some $d\in D$ with $|h(X_i)-d(X_i)|\le\varepsilon$ for all $i$.
--
--   **Statement.** There is a set $L$ of at most $|D|^K$ vectors in $\mathbb R^n$ such that, for every $f=(f_1,\dots,f_K)\in\mathcal H^K$ (Zhang's $H_{A,K}$), some $l\in L$ satisfies
--   $$
--   \big|\Psi_{Y_i}(f(X_i))-l_i\big|\le\gamma_A\,\varepsilon\qquad(i=1,\dots,n).
--   $$
--   Consequently,
--   $$
--   N(\gamma_A\varepsilon,\mathcal F_{A,K},\ell_\infty(Q_n))\le N(\varepsilon,\mathcal H,\ell_\infty(Q_n))^K ,
--   $$
--   where $\mathcal F_{A,K}=\{(x,y)\mapsto\Psi_y(f(x)):f\in H_{A,K}\}$. Taking logarithms and inserting the kernel covering bound for $H_A$ (Zhang 2002, Theorem 4) gives Lemma 17.
--
--   **Formalization Note.** The covering centres of $\mathcal F_{A,K}$ are given by their values on the sample, as vectors in $\mathbb R^n$. Assumption 15 is phrased with an explicit coordinatewise bound $\delta$ in place of $\sup_k|f_k-f'_k|$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 5, Assumption 15, Definition 16 and the proof of Lemma 17

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem multiclass_loss_class_cover_from_scalar_cover {K n : ℕ} {X : Type*} (Ψ : Fin K → (Fin K → ℝ) → ℝ) (A γ ε : ℝ)
    (hLip : ∀ f f' : Fin K → ℝ, (∀ c, |f c| ≤ A) → (∀ c, |f' c| ≤ A) →
      ∀ δ : ℝ, (∀ k, |f k - f' k| ≤ δ) → ∀ c, |Ψ c f - Ψ c f'| ≤ γ * δ)
    (H : Set (X → ℝ)) (hH : ∀ h ∈ H, ∀ x, |h x| ≤ A)
    (xs : Fin n → X) (ys : Fin n → Fin K) (D : Finset (X → ℝ)) (hD : ↑D ⊆ H)
    (hcov : ∀ h ∈ H, ∃ d ∈ D, ∀ i, |h (xs i) - d (xs i)| ≤ ε) :
    ∃ L : Finset (Fin n → ℝ), L.card ≤ D.card ^ K ∧
      ∀ f : Fin K → X → ℝ, (∀ c, f c ∈ H) →
        ∃ l ∈ L, ∀ i, |Ψ (ys i) (fun c => f c (xs i)) - l i| ≤ γ * ε := by sorry

end FoundationsML.MultiClass
