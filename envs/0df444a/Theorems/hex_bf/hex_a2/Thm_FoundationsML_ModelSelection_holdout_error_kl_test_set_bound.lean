-- Prove2me | Theorems.hex_bf.hex_a2.Thm_FoundationsML_ModelSelection_holdout_error_kl_test_set_bound
-- name    : FoundationsML.ModelSelection.holdout_error_kl_test_set_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:53:06.664324+00:00
-- url     : https://prove2.me/theorems/bfa2dcef-e698-5832-8643-e8cc3433c26d
-- title:
--   Relative-entropy test-set bound: w.p. $\ge1-\delta$, $\widehat R_S\le R\Rightarrow\mathrm{kl}(\widehat R_S\|R)\le\log(1/\delta)/m$
-- statement:
--   The relative-entropy confidence bound for the true error of a fixed hypothesis evaluated on a hold-out (test) sample.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling and $h$ a hypothesis whose disagreement set $\{x : h(x)\ne c(x)\}$ is measurable, and write $R=R(h)=\mathbb P_{x\sim D}[h(x)\ne c(x)]$, assumed to satisfy $R<1$. For a sample $S\sim D^m$ with $m\ge1$, let $\widehat R_S=\widehat R_S(h)$ be the empirical error on $S$. Then for every $\delta>0$, with probability at least $1-\delta$,
--   $$\widehat R_S\le R\ \Longrightarrow\ \mathrm{kl}\big(\widehat R_S\,\big\|\,R\big)\le\frac{\log(1/\delta)}{m},\qquad\mathrm{kl}(q\,\|\,R)=q\log\frac qR+(1-q)\log\frac{1-q}{1-R}.$$
--
--   Equivalently, with probability at least $1-\delta$ the true error lies below the upper inverse $\sup\{p\ge\widehat R_S:\mathrm{kl}(\widehat R_S\|p)\le\log(1/\delta)/m\}$. This is the tightest practical upper confidence bound on the error of a classifier evaluated on held-out data. It implies the Hoeffding bound $R\le\widehat R_S+\sqrt{\log(1/\delta)/(2m)}$ used for validation in Section 4.4, and it yields the fast rate $R\le\log(1/\delta)/m$ when $\widehat R_S=0$.
--
--   **Formalization Note.** $\mathrm{kl}$ is written with Lean's real logarithm, which satisfies $0\cdot\log0=0$, so $\widehat R_S=0$ gives $\mathrm{kl}(0\|R)=\log\frac1{1-R}$. No measurability of the event is required; the probability is Lean's outer measure.
-- source:
--   J. Langford, Tutorial on Practical Prediction Theory for Classification, JMLR 6 (2005), Section 3 (test set bound and its relative-entropy Chernoff relaxation); Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation), pp. 68-71

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Relative-entropy test-set bound for the hold-out error of a fixed hypothesis (Langford 2005,
test-set bound, relative-entropy form; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.4): with probability at least `1 − δ`,
either `R̂_S(h) > R(h)` or `kl(R̂_S(h) ‖ R(h)) ≤ log(1/δ)/m`. -/
theorem holdout_error_kl_test_set_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (hR1 : GeneralizationError D c h < 1) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h ≤ GeneralizationError D c h →
          EmpiricalError S c h * Real.log (EmpiricalError S c h / GeneralizationError D c h) +
            (1 - EmpiricalError S c h) *
              Real.log ((1 - EmpiricalError S c h) / (1 - GeneralizationError D c h)) ≤
            Real.log (1 / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
