-- Prove2me | Theorems.hex_68.hex_b0.Thm_UniformKIV_strassen_dudley_euclidean
-- name    : UniformKIV.strassen_dudley_euclidean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:53:36.826052+00:00
-- url     : https://prove2.me/theorems/68b075ed-ca03-5b0c-8249-4f6fd180330c
-- title:
--   Strassen–Dudley coupling theorem in $\mathbb R^m$
-- statement:
--   Let $P$ and $Q$ be Borel probability measures on $\mathbb R^m$, and let $\delta\ge0$ and $\varepsilon\in\mathbb R$. Suppose that for every closed set $F\subseteq\mathbb R^m$
--
--   $$P(F)\le Q(F^{\delta})+\varepsilon,\qquad F^{\delta}=\{y:\operatorname{dist}(y,F)\le\delta\}.$$
--
--   Then for every $\delta'>\delta$ and every $\gamma>0$ there is a probability measure $\pi$ on $\mathbb R^m\times\mathbb R^m$ with marginals $P$ and $Q$ such that
--
--   $$\pi\{(x,y):\|x-y\|>\delta'\}\le\varepsilon+\gamma .$$
--
--   This is Strassen's theorem in the form of Dudley: a bound on the Lévy–Prokhorov-type distance at level $\delta$ yields a coupling of the two laws under which they are $\delta'$-close outside an event of probability about $\varepsilon$. It converts Zaitsev's Lévy–Prokhorov estimate into a coupling.
--
--   **Formalization Note.** The slack $\delta'>\delta$, $\gamma>0$ is allowed in the conclusion; Dudley's Theorem 11.6.2 gives the conclusion for every $\delta'>\delta$ with $\gamma=0$.
-- source:
--   R. M. Dudley, Real Analysis and Probability (2nd ed., Cambridge 2002), Theorem 11.6.2 (Strassen's theorem); V. Strassen, The existence of probability measures with given marginals, Ann. Math. Statist. 36 (1965) 423-439, Theorem 11. Used as eq. (18) in A. Yu. Zaitsev, Estimates of transport distance in the central limit theorem, arXiv:2511.02033.

import Mathlib

open MeasureTheory

theorem UniformKIV.strassen_dudley_euclidean (m : ℕ) (P Q : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (δ ε : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ F : Set (EuclideanSpace ℝ (Fin m)), IsClosed F →
      (P F).toReal ≤ (Q (Metric.cthickening δ F)).toReal + ε)
    (δ' : ℝ) (hδ' : δ < δ') (γ : ℝ) (hγ : 0 < γ) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)),
      IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      (π {p | δ' < ‖p.1 - p.2‖}).toReal ≤ ε + γ := by sorry
