-- Prove2me | Theorems.hex_8f.hex_1d.Thm_FoundationsML_MultiClass_rademacher_bound_empirical_measurable_suprema
-- name    : FoundationsML.MultiClass.rademacher_bound_empirical_measurable_suprema
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:28.35788+00:00
-- url     : https://prove2.me/theorems/8f1d62e8-cd16-50ef-94d8-d8ebac1ed117
-- title:
--   Theorem 3.3 (3.4): empirical Rademacher bound under measurable suprema
-- statement:
--   This is Theorem 3.3, inequality (3.4), the data-dependent Rademacher-complexity generalization bound, under the book's standing assumption that suprema over the function class are measurable.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal Z$, let $G$ be a family of measurable functions $g:\mathcal Z\to[0,1]$, and let $m\ge1$. Assume the following suprema over $G$ are measurable functions of the samples:
--
--   1. the uniform deviation $\Phi(S)=\sup_{g\in G}\bigl(\mathbb E_D[g]-\widehat{\mathbb E}_S[g]\bigr)$;
--   2. the ghost-sample supremum $(S,S')\mapsto\sup_{g\in G}\frac1m\sum_{i=1}^m\bigl(g(z_i')-g(z_i)\bigr)$;
--   3. for each sign vector $\sigma\in\{\pm1\}^m$, the supremum $S\mapsto\sup_{g\in G}\frac1m\sum_{i=1}^m\sigma_ig(z_i)$ in the definition of $\widehat{\mathfrak R}_S(G)$.
--
--   Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over an i.i.d. sample $S=(z_1,\dots,z_m)\sim D^m$, every $g\in G$ satisfies
--   $$
--   \mathbb E[g(z)]\le\frac1m\sum_{i=1}^m g(z_i)+2\,\widehat{\mathfrak R}_S(G)+3\sqrt{\frac{\log\frac2\delta}{2m}} .
--   $$
--
--   Unlike (3.3), the right-hand side is computable from the sample: the expected Rademacher complexity is replaced by the empirical one. The book uses this form for its data-dependent bounds, and the multi-class margin bound (Theorem 9.2) has the matching empirical variant. The measurability assumptions follow footnote 3 on p. 30: "We assume implicitly that the supremum over the family G in this definition is measurable and in general will adopt the same assumption throughout this book for other suprema over a class of functions."
--
--   **Formalization Note** $\widehat{\mathfrak R}_S(G)$ is `EmpiricalRademacherComplexity G S`, the average over all $2^m$ sign vectors of the supremum. The probability of the event is its outer measure under `Measure.pi`, converted to a real number.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Theorem 3.3, inequality (3.4), p. 31 (proof combining (3.13)-(3.15) at delta/2); measurability per footnote 3, p. 30

import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.MultiClass

theorem rademacher_bound_empirical_measurable_suprema {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (G : Set (Z → ℝ))
    (hGb : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (hGm : ∀ g ∈ G, Measurable g)
    (m : ℕ) (hm : 0 < m)
    (hΦ : Measurable (fun S : Fin m → Z =>
      sSup ((fun g : Z → ℝ => (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G)))
    (hghost : Measurable (fun W : (Fin m → Z) × (Fin m → Z) =>
      sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G)))
    (hrad : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → Z =>
      sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → Z | ∀ g ∈ G, (∫ z, g z ∂D) ≤ (1 / (m : ℝ)) * ∑ i, g (S i) +
        2 * EmpiricalRademacherComplexity G S + 3 * Real.sqrt (Real.log (2 / δ) / (2 * m))}).toReal := by
  sorry

end FoundationsML.MultiClass
