-- Prove2me | Theorems.hex_8a.hex_83.Thm_FoundationsML_MultiClass_ovo_error_bound_tight
-- name    : FoundationsML.MultiClass.ovo_error_bound_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:53:55.414066+00:00
-- url     : https://prove2.me/theorems/8a836609-1f8d-5b04-89b2-9877627c33c7
-- title:
--   The OVO bound $(k-1)r$ is attained (Exercise 9.6)
-- statement:
--   This answers Exercise 9.6: the one-versus-one error bound $(k-1)r$ of Section 9.4.2 is attained.
--
--   For every number of classes $k\ge2$ and every $r\ge0$ with $(k-1)r\le1$, there exist the following data:
--
--   1. a probability space $(\mathcal X,D)$ and a measurable labeling $f:\mathcal X\to\{1,\dots,k\}$;
--   2. measurable, antisymmetric pairwise classifiers $h_{ll'}$ ($h_{l'l}=-h_{ll'}$), where $h_{ll'}(x)=+1$ means "class $l'$ over class $l$";
--   3. an OVO majority-vote hypothesis $h$ satisfying (9.17): $h(x)$ maximizes the number of pairwise wins.
--
--   These data satisfy two properties. Each pairwise classifier has conditional error exactly $r$ on its two classes:
--   $$
--   \Pr\bigl[f(x)\in\{l,l'\},\ h_{ll'}(x)\text{ wrong}\bigr]=r\,\Pr\bigl[f(x)\in\{l,l'\}\bigr].
--   $$
--   The OVO hypothesis has error exactly $(k-1)r$:
--   $$
--   \Pr\bigl[h(x)\ne f(x)\bigr]=(k-1)\,r .
--   $$
--
--   So the guarantee of `ovo_error_le` cannot be improved. In the construction, $\mathcal X=\{1,\dots,k\}^2$ and the point $(y,j)$ has class $y$. Its tournament ranks $j$ first, then $y$, then the remaining classes. The point $(y,y)$ has mass $(1-(k-1)r)/k$, and each $(y,j)$ with $j\ne y$ has mass $r/k$. The classifier $h_{ll'}$ errs exactly on $(l',l)$ and $(l,l')$, and OVO predicts $j$ at $(y,j)$.
--
--   **Formalization Note** Classifier outputs are `Bool` (`true` for $+1$). The space, measure, labeling, classifiers and vote are existentially quantified.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.6, p. 238; Section 9.4.2, eq. (9.17), pp. 229-230

import Mathlib

open MeasureTheory

namespace FoundationsML.MultiClass

theorem ovo_error_bound_tight (k : ℕ) (hk : 2 ≤ k) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : ((k : ℝ) - 1) * r ≤ 1) :
    ∃ (X : Type) (_ : MeasurableSpace X) (D : Measure X) (_ : IsProbabilityMeasure D)
      (f : X → Fin k) (c : Fin k → Fin k → X → Bool) (h : X → Fin k),
      Measurable f ∧ (∀ l l', Measurable (c l l')) ∧
      (∀ l l', l ≠ l' → ∀ x, c l' l x = !c l l' x) ∧
      (∀ l l', l ≠ l' →
        (D {x | (f x = l ∨ f x = l') ∧ (c l l' x = true ↔ f x = l)}).toReal =
          r * (D {x | f x = l ∨ f x = l'}).toReal) ∧
      (∀ x l', (Finset.univ.filter fun l => l ≠ l' ∧ c l l' x = true).card ≤
        (Finset.univ.filter fun l => l ≠ h x ∧ c l (h x) x = true).card) ∧
      (D {x | h x ≠ f x}).toReal = ((k : ℝ) - 1) * r := by sorry

end FoundationsML.MultiClass
