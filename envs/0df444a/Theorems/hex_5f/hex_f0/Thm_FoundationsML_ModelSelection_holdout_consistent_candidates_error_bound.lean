-- Prove2me | Theorems.hex_5f.hex_f0.Thm_FoundationsML_ModelSelection_holdout_consistent_candidates_error_bound
-- name    : FoundationsML.ModelSelection.holdout_consistent_candidates_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:30:54.620891+00:00
-- url     : https://prove2.me/theorems/5ff0bc4e-aef7-41b5-9d60-7865a7e25769
-- title:
--   Consistent candidates on a hold-out set: $\widehat R_S(g_j)=0\Rightarrow R(g_j)\le\log(K/\delta)/m$
-- statement:
--   Candidates that make no mistakes on a hold-out sample have small true error, at the fast rate $\log(K/\delta)/m$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets, fixed independently of the hold-out sample $S\sim D^m$, $m\ge1$. Write $R(g)=\mathbb P_{x\sim D}[g(x)\ne c(x)]$ and $\widehat R_S(g)$ for the empirical error on $S$. Then for every $\delta>0$, with probability at least $1-\delta$, simultaneously for all $j$,
--   $$\widehat R_S(g_j)=0\ \Longrightarrow\ R(g_j)\le\frac{\log(K/\delta)}{m}.$$
--
--   This is the finite-class consistent-hypothesis bound (the realizable-case argument of Theorem 2.5), applied to candidates validated on a hold-out set as in the cross-validation procedure of Section 4.4. If the validation-error minimizer has zero validation error, its true error is at most $\log(K/\delta)/m$. The Hoeffding-based analysis only gives $\sqrt{\log(2K/\delta)/(2m)}$.
--
--   **Formalization Note.** For $K=0$ the event is the whole sample space, and the bound is vacuous when $\delta\ge K$. No measurability of the joint event is required; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation), pp. 68-71, with the consistent-hypothesis argument of Theorem 2.5 (learning bounds, finite H, consistent case)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Realizable-case guarantee for hold-out validation among `K` fixed candidates
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4;
consistent-hypothesis bound of Theorem 2.5): with probability at least `1 − δ`, every candidate
with zero validation error has `R(g_j) ≤ log(K/δ) / m`. -/
theorem holdout_consistent_candidates_error_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, EmpiricalError S c (g j) = 0 →
          GeneralizationError D c (g j) ≤ Real.log (K / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
