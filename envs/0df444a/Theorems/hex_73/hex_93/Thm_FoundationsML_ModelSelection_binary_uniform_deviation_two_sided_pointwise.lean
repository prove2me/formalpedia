-- Prove2me | Theorems.hex_73.hex_93.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_two_sided_pointwise
-- name    : FoundationsML.ModelSelection.binary_uniform_deviation_two_sided_pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:46:19.933466+00:00
-- url     : https://prove2.me/theorems/7393d2c5-d3e2-40d8-b17b-aca3f7070b53
-- title:
--   Two-sided uniform deviation: $|R(h)-\widehat R_S(h)|\le\mathfrak R_m(H)+\sqrt{\log(2/\delta)/(2m)}$
-- statement:
--   Two-sided uniform deviation bound for binary classification (Theorem 3.5 for $H$ and $-H$).
--
--   Let $D$ be a distribution on $\mathcal X$ and $c:\mathcal X\to\{-1,+1\}$ a measurable target. Let $H$ be a nonempty set of measurable hypotheses $h:\mathcal X\to\{-1,+1\}$ that is pointwise separable: some countable $H_0\subseteq H$ approximates every $h\in H$ pointwise by a sequence in $H_0$. Write
--   $$R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)],\qquad \widehat R_S(h)=\frac1m\sum_{i=1}^m 1_{h(x_i)\ne c(x_i)}$$
--   for the generalization and empirical errors, and $\mathfrak R_m(H)$ for the Rademacher complexity of $H$.
--
--   Then for $m\ge1$ and $\delta\in(0,1)$, the event
--   $$\Big\{S:\ \forall h\in H,\ \big|R(h)-\widehat R_S(h)\big|\le\mathfrak R_m(H)+\sqrt{\frac{\log(2/\delta)}{2m}}\Big\}$$
--   is measurable, and it has probability at least $1-\delta$ over $S\sim D^m$.
--
--   This is the two-sided form of the generalization bound of Chapter 3. It controls $\sup_{h\in H}|R(h)-\widehat R_S(h)|$, the quantity on the right-hand side of (4.3) in Proposition 4.1 (ERM), and hence the estimation error of ERM.
--
--   **Formalization Note** Pointwise separability, via a countable dense $H_0$, is assumed so that the supremum over $H$ is measurable, as in `binary_uniform_deviation_pointwise`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 3.5 (p. 33, Eq. 3.17) applied to H and -H; used for the right-hand side of (4.3), Section 4.2, p. 63

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Two-sided uniform deviation bound for a `{−1,+1}`-valued, pointwise separable hypothesis set
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Theorem 3.5
(p. 33) applied to `H` and to `−H`, as used for the right-hand side of (4.3), Section 4.2, p. 63):
with probability at least `1 − δ` over `S ∼ D^m`, every `h ∈ H` satisfies
`|R(h) − R̂_S(h)| ≤ R_m(H) + sqrt(log(2/δ)/(2m))`; the good event is measurable. -/
theorem binary_uniform_deviation_two_sided_pointwise {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin m → X | ∀ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| ≤
        RademacherComplexity D H m + Real.sqrt (Real.log (2 / δ) / (2 * m))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h ∈ H,
        |GeneralizationError D c h - EmpiricalError S c h| ≤
          RademacherComplexity D H m + Real.sqrt (Real.log (2 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.ModelSelection
