-- Prove2me | Theorems.hex_4e.hex_0c.Thm_FoundationsML_MultiClass_ovo_error_le
-- name    : FoundationsML.MultiClass.ovo_error_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:09.686289+00:00
-- url     : https://prove2.me/theorems/4e0c00a7-c10b-58d6-a848-177676ff198f
-- title:
--   One-versus-one error bound: $R(h_{\mathrm{OVO}})\le(k-1)r$
-- statement:
--   This is the error guarantee of the one-versus-one (OVO) technique (Section 9.4.2): if every pairwise classifier has generalization error at most $r$, then the OVO majority-vote hypothesis has error at most $(k-1)r$.
--
--   **Setting.**
--
--   1. *Data.* $D$ is a distribution on $\mathcal X$, and $f:\mathcal X\to\mathcal Y=\{1,\dots,k\}$ is a measurable target labeling.
--   2. *Pairwise classifiers.* For each pair of distinct classes $(l,l')$ there is a measurable binary classifier $h_{ll'}:\mathcal X\to\{-1,+1\}$, where $h_{ll'}(x)=+1$ means "class $l'$ over class $l$". The family is antisymmetric: $h_{l'l}=-h_{ll'}$.
--   3. *Pairwise errors.* The error of $h_{ll'}$ is measured on the points of classes $l$ and $l'$:
--   $$
--   \Pr\bigl[f(x)\in\{l,l'\},\ h_{ll'}(x)\text{ wrong}\bigr]\le r\,\Pr\bigl[f(x)\in\{l,l'\}\bigr].
--   $$
--   Equivalently, the conditional error given $f(x)\in\{l,l'\}$ is at most $r$.
--   4. *Majority vote.* $h:\mathcal X\to\mathcal Y$ is any OVO majority-vote hypothesis (9.17): for every $x$, $h(x)$ maximizes the number of wins $\bigl|\{l\ne l':h_{ll'}(x)=+1\}\bigr|$ over $l'\in\mathcal Y$, with ties broken arbitrarily.
--
--   **Statement.**
--   $$
--   \Pr_{x\sim D}\bigl[h(x)\ne f(x)\bigr]\le(k-1)\,r .
--   $$
--
--   The book's argument: if $x$ has class $l'$ and every $h_{ll'}$, $l\ne l'$, classifies it correctly, then $l'$ has $k-1$ wins and no other class can reach $k-1$. A misclassified point is therefore misclassified by one of its $k-1$ relevant pairwise classifiers. Exercise 9.6 asks to show that $(k-1)r$ can be attained.
--
--   **Formalization Note** Classifier outputs are `Bool` (`true` for $+1$). The pairwise error condition is stated multiplicatively so that it is meaningful even when $\Pr[f(x)\in\{l,l'\}]=0$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.4.2 (one-versus-one), eq. (9.17), pp. 229-230

import Mathlib

open MeasureTheory

namespace FoundationsML.MultiClass

theorem ovo_error_le {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (f : X → Fin k) (hf : Measurable f) (c : Fin k → Fin k → X → Bool)
    (hcm : ∀ l l', Measurable (c l l'))
    (hanti : ∀ l l', l ≠ l' → ∀ x, c l' l x = !c l l' x) (r : ℝ)
    (herr : ∀ l l', l ≠ l' →
      (D {x | (f x = l ∨ f x = l') ∧ (c l l' x = true ↔ f x = l)}).toReal ≤
        r * (D {x | f x = l ∨ f x = l'}).toReal)
    (h : X → Fin k)
    (hvote : ∀ x l', (Finset.univ.filter fun l => l ≠ l' ∧ c l l' x = true).card ≤
      (Finset.univ.filter fun l => l ≠ h x ∧ c l (h x) x = true).card) :
    (D {x | h x ≠ f x}).toReal ≤ ((k : ℝ) - 1) * r := by sorry

end FoundationsML.MultiClass
