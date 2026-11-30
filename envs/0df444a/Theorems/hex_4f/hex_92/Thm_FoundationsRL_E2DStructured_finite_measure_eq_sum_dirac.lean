-- Prove2me | Theorems.hex_4f.hex_92.Thm_FoundationsRL_E2DStructured_finite_measure_eq_sum_dirac
-- name    : FoundationsRL.E2DStructured.finite_measure_eq_sum_dirac
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:23:35.165906+00:00
-- url     : https://prove2.me/theorems/4f929c80-e9ff-43ca-b447-b90b97b94dd1
-- title:
--   Every measure on a finite measurable space is a combination of point masses
-- statement:
--   Let $(D,\mathcal A)$ be a finite set with an arbitrary $\sigma$-algebra $\mathcal A$ (not necessarily the power set), and let $\mu$ be a measure on $(D,\mathcal A)$. Then there are weights $w_e\in[0,\infty]$, $e\in D$, with
--   $$\mu=\sum_{e\in D}w_e\,\delta_e$$
--   as measures on $(D,\mathcal A)$, where $\delta_e$ is the point mass at $e$.
--
--   When $\mathcal A$ separates points this is the familiar description of measures on a finite set. For a general $\sigma$-algebra one puts the mass of each atom of $\mathcal A$ on a single representative point. The result identifies $\Delta(\Pi)$ for finite $\Pi$ with the standard simplex, which is the compact player in the minimax argument for Proposition 24.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §4.6, Proposition 24, p. 80 (for finite $\Pi$, $\Delta(\Pi)$ is the probability simplex)

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace FoundationsRL.E2DStructured

theorem finite_measure_eq_sum_dirac {D : Type*} [MeasurableSpace D] [Fintype D] (μ : Measure D) :
    ∃ w : D → ℝ≥0∞, μ = ∑ e, w e • Measure.dirac e := by sorry

end FoundationsRL.E2DStructured
