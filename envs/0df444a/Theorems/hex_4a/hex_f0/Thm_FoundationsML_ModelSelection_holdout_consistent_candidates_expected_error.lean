-- Prove2me | Theorems.hex_4a.hex_f0.Thm_FoundationsML_ModelSelection_holdout_consistent_candidates_expected_error
-- name    : FoundationsML.ModelSelection.holdout_consistent_candidates_expected_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:59:19.830333+00:00
-- url     : https://prove2.me/theorems/4af0ff67-7c3a-4538-a3a6-bd461612f970
-- title:
--   Expected fast rate for consistent candidates: $\mathbb E[\max_jR(g_j)\mathbf 1\{\widehat R_S(g_j)=0\}]\le(2\log K+1)/m$
-- statement:
--   In expectation, the worst true error among the candidates that make no mistakes on a hold-out sample is $O(\log K/m)$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$, $K\ge1$, hypotheses with measurable disagreement sets, fixed independently of the hold-out sample $S\sim D^m$, $m\ge1$. Write $R(g)=\mathbb P_{x\sim D}[g(x)\ne c(x)]$ and $\widehat R_S(g)$ for the empirical error on $S$. Then
--   $$\mathop{\mathbb E}_{S\sim D^m}\Big[\max_{0\le j<K}R(g_j)\,\mathbf 1\{\widehat R_S(g_j)=0\}\Big]\le\frac{2\log K+1}{m}.$$
--
--   Consequently, any selection rule that returns a candidate with zero validation error, whenever one exists, has expected true error, on the event that it succeeds, at most $(2\log K+1)/m$. This is the in-expectation counterpart of `holdout_consistent_candidates_error_bound`, for the cross-validation procedure of Section 4.4.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation), pp. 68-71, with the consistent-hypothesis argument of Theorem 2.5 (learning bounds, finite H, consistent case), in expectation

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected fast rate for realizable hold-out validation among `K ≥ 1` fixed candidates
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4;
in-expectation form of the consistent-case bound of Theorem 2.5):
`E[max_j R(g_j)·1{R̂_S(g_j) = 0}] ≤ (2 log K + 1)/m`. -/
theorem holdout_consistent_candidates_expected_error {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (hK : 0 < K) (g : Fin K → X → Y)
    (hA : ∀ j, MeasurableSet {x | g j x ≠ c x}) (m : ℕ) (hm : 0 < m) :
    ∫ S, (⨆ j : Fin K, {S : Fin m → X | EmpiricalError S c (g j) = 0}.indicator
        (fun _ => GeneralizationError D c (g j)) S) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      (2 * Real.log K + 1) / m := by sorry

end FoundationsML.ModelSelection
