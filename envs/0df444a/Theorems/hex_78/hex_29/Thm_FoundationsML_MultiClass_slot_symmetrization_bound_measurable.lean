-- Prove2me | Theorems.hex_78.hex_29.Thm_FoundationsML_MultiClass_slot_symmetrization_bound_measurable
-- name    : FoundationsML.MultiClass.slot_symmetrization_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:20:18.493202+00:00
-- url     : https://prove2.me/theorems/782996f1-e8fc-5008-b604-346f3904103a
-- title:
--   Slot-indexed Theorem 3.3 under measurability of the suprema
-- statement:
--   This is a slot-indexed form of the Rademacher generalization bound (Theorem 3.3, inequality (3.3)). It is stated under the book's standing assumption that the relevant suprema over the function class are measurable, instead of a countability or separability hypothesis.
--
--   **Setting.** Let $D$ be a probability distribution on $\mathcal X$ and $m\ge1$. Let $\Theta$ be a nonempty parameter set. Each $p\in\Theta$ comes with a number $e(p)$ and measurable losses $\ell_p(s,\cdot):\mathcal X\to[0,1]$ indexed by the $2m$ slots $s\in\{1,\dots,m\}\sqcup\{1',\dots,m'\}$; the slots $i$ hold the sample and the slots $i'$ hold a ghost sample.
--
--   **Hypotheses.**
--
--   1. For each $p\in\Theta$ there is $q\in\Theta$ with the same sample-slot losses and $e(p)\le\mathbb E_D[\ell_q(i',\cdot)]$ for every $i$.
--   2. $\Theta$ is closed under exchanging the sample slot $i$ with the ghost slot $i'$ for any set of indices $i$.
--   3. The expected empirical Rademacher averages of the sample slots and of the ghost slots are both at most $B$.
--   4. Measurability, as in the book's footnote: the uniform deviation $S\mapsto\sup_{p\in\Theta}\bigl(e(p)-\frac1m\sum_i\ell_p(i,x_i)\bigr)$, the ghost-sample supremum $(S,S')\mapsto\sup_{p\in\Theta}\frac1m\sum_i\bigl(\ell_p(i',x_i')-\ell_p(i,x_i)\bigr)$, and for each sign vector $\sigma$ the suprema $S\mapsto\sup_{p\in\Theta}\frac1m\sum_i\sigma_i\ell_p(s_i,x_i)$ on either half are measurable.
--
--   **Conclusion.** For every $\delta\in(0,1)$,
--   $$
--   \Pr_{S\sim D^m}\Bigl[\sup_{p\in\Theta}\Bigl(e(p)-\frac1m\sum_{i=1}^m\ell_p(i,x_i)\Bigr)\le 2B+\sqrt{\frac{\log\frac1\delta}{2m}}\Bigr]\ge1-\delta .
--   $$
--
--   This is exactly the argument of Theorem 3.3 (McDiarmid's inequality plus symmetrization with a ghost sample). The book carries it out under footnote 3 on p. 30: "We assume implicitly that the supremum over the family G in this definition is measurable and in general will adopt the same assumption throughout this book for other suprema over a class of functions." The companion theorems `slot_symmetrization_bound_expected` and `slot_symmetrization_bound_pointwise` obtain the same conclusion from countable density instead.
--
--   **Formalization Note.** The slots are `Fin m ⊕ Fin m`, sign vectors are Boolean, and the probability is the product measure `Measure.pi`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 31 (PDF p. 48), Theorem 3.3, inequality (3.3) and its proof (eqs. (3.5)-(3.13)), under the standing measurability assumption of footnote 3, p. 30 (PDF p. 47).

import Mathlib

open MeasureTheory

namespace FoundationsML.MultiClass
theorem slot_symmetrization_bound_measurable {X P : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (m : ℕ) (hm : 0 < m) (Θ : Set P) (hΘ : Θ.Nonempty)
    (ℓ : P → Fin m ⊕ Fin m → X → ℝ) (e : P → ℝ)
    (hℓb : ∀ p s x, ℓ p s x ∈ Set.Icc (0 : ℝ) 1)
    (hℓm : ∀ p s, Measurable (ℓ p s))
    (h1 : ∀ p ∈ Θ, ∃ q ∈ Θ, (∀ i, ℓ q (Sum.inl i) = ℓ p (Sum.inl i)) ∧
      ∀ i, e p ≤ ∫ x, ℓ q (Sum.inr i) x ∂D)
    (h2 : ∀ τ : Fin m → Bool, ∀ p ∈ Θ, ∃ q ∈ Θ, ∀ i,
      ℓ q (Sum.inl i) = ℓ p (if τ i then Sum.inl i else Sum.inr i) ∧
      ℓ q (Sum.inr i) = ℓ p (if τ i then Sum.inr i else Sum.inl i))
    (B : ℝ)
    (hBl : ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inl i) (S i)) '' Θ)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ B)
    (hBr : ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inr i) (S i)) '' Θ)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ B)
    (hdevm : Measurable (fun S : Fin m → X =>
        sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ)))
    (hJ : Measurable (fun Z : (Fin m → X) × (Fin m → X) =>
        sSup ((fun p => (1 / (m : ℝ)) *
          ∑ i, (ℓ p (Sum.inr i) (Z.2 i) - ℓ p (Sum.inl i) (Z.1 i))) '' Θ)))
    (hsl : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X => sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inl i) (S i)) '' Θ)))
    (hsr : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X => sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inr i) (S i)) '' Θ)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ)
        ≤ 2 * B + Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
