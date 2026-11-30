-- Prove2me | Theorems.hex_da.hex_f9.Thm_FoundationsML_MultiClass_rademacher_le_empirical_whp
-- name    : FoundationsML.MultiClass.rademacher_le_empirical_whp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:00:40.973927+00:00
-- url     : https://prove2.me/theorems/daf969f3-31c8-4fbd-bbfd-1f30c99c521d
-- title:
--   $\mathfrak R_m(G)\le\widehat{\mathfrak R}_S(G)+\sqrt{\log(1/\delta)/(2m)}$ w.h.p. (3.14)
-- statement:
--   The Rademacher complexity is, with high probability, at most the empirical Rademacher complexity plus a deviation term.
--
--   Let $D$ be a probability distribution on $\mathcal Z$, let $G$ be a family of functions $\mathcal Z\to[0,1]$, let $m\ge1$, and assume that $S\mapsto\widehat{\mathfrak R}_S(G)$ is measurable (the book's footnote 3). Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$,
--   $$
--   \mathfrak R_m(G)\le\widehat{\mathfrak R}_S(G)+\sqrt{\frac{\log\frac1\delta}{2m}} .
--   $$
--
--   This is inequality (3.14) in the proof of Theorem 3.3, stated there with $\delta/2$ in place of $\delta$. It follows from McDiarmid's inequality, because changing one sample point changes $\widehat{\mathfrak R}_S(G)$ by at most $1/m$. Combined with (3.7) by a union bound, it gives the data-dependent bound (3.4).
--
--   **Formalization Note.** $\mathfrak R_m(G)$ and $\widehat{\mathfrak R}_S(G)$ are the platform's `RademacherComplexity` and `EmpiricalRademacherComplexity`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 32 (PDF p. 49), proof of Theorem 3.3, inequality (3.14): 'changing one point in S changes R_S(G) by at most 1/m. Then, using again McDiarmid's inequality, with probability 1 - delta/2 ... R_m(G) <= R_S(G) + sqrt(log(2/delta)/(2m))'.

import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.MultiClass
theorem rademacher_le_empirical_whp {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (G : Set (Z → ℝ))
    (hGb : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) (hm : 0 < m)
    (hR : Measurable (fun S : Fin m → Z => EmpiricalRademacherComplexity G S))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → Z | RademacherComplexity D G m ≤
        EmpiricalRademacherComplexity G S + Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  sorry

end FoundationsML.MultiClass
