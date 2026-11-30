-- Prove2me | Theorems.hex_90.hex_3a.Thm_FoundationsML_MultiClass_rademacher_bound_measurable_suprema
-- name    : FoundationsML.MultiClass.rademacher_bound_measurable_suprema
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:23.153623+00:00
-- url     : https://prove2.me/theorems/903a6c1b-26a8-5086-9db9-7363b4489386
-- title:
--   Theorem 3.3 (3.3) under the book's measurability assumption
-- statement:
--   This is Theorem 3.3, inequality (3.3), the Rademacher-complexity generalization bound, under the book's standing assumption that suprema over the function class are measurable.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal Z$, let $G$ be a family of measurable functions $g:\mathcal Z\to[0,1]$, and let $m\ge1$. Assume the following suprema over $G$ are measurable functions of the samples:
--
--   1. the uniform deviation $\Phi(S)=\sup_{g\in G}\bigl(\mathbb E_D[g]-\widehat{\mathbb E}_S[g]\bigr)$;
--   2. the ghost-sample supremum $(S,S')\mapsto\sup_{g\in G}\frac1m\sum_{i=1}^m\bigl(g(z_i')-g(z_i)\bigr)$;
--   3. for each sign vector $\sigma\in\{\pm1\}^m$, the supremum $S\mapsto\sup_{g\in G}\frac1m\sum_{i=1}^m\sigma_ig(z_i)$ in the definition of $\widehat{\mathfrak R}_S(G)$.
--
--   Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over an i.i.d. sample $S=(z_1,\dots,z_m)\sim D^m$, every $g\in G$ satisfies
--   $$
--   \mathbb E[g(z)]\le\frac1m\sum_{i=1}^m g(z_i)+2\,\mathfrak R_m(G)+\sqrt{\frac{\log\frac1\delta}{2m}} .
--   $$
--
--   Theorem 3.3 is the general tool behind all Rademacher-based bounds in the book, and it is the step "By theorem 3.3" in the proof of Theorem 9.2. The book states it under footnote 3 on p. 30: "We assume implicitly that the supremum over the family G in this definition is measurable and in general will adopt the same assumption throughout this book for other suprema over a class of functions." Without measurability hypotheses the statement fails for some exotic classes, which is why the sibling formalization `FoundationsML.RademacherVC.rademacher_generalization_bound_v2` was disproved.
--
--   **Formalization Note.** $\mathfrak R_m(G)$ is the platform's `RademacherComplexity` (the integral of `EmpiricalRademacherComplexity` over $D^m$). Sign vectors are Boolean, and the probability is the product measure of the good set.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 31 (PDF p. 48), Theorem 3.3, inequality (3.3), with the standing assumption of footnote 3, p. 30 (PDF p. 47); used in the proof of Theorem 9.2, p. 217.

import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.MultiClass
theorem rademacher_bound_measurable_suprema {Z : Type*} [MeasurableSpace Z]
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
        2 * RademacherComplexity D G m + Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  sorry

end FoundationsML.MultiClass
