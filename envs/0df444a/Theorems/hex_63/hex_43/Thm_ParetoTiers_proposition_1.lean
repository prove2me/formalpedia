-- Prove2me | Theorems.hex_63.hex_43.Thm_ParetoTiers_proposition_1
-- name    : ParetoTiers.proposition_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:04.086727+00:00
-- url     : https://prove2.me/theorems/6343e34f-5673-5bcc-908d-037666e9cf32
-- title:
--   Proposition 1 — lane pricing: three or more lanes allow a deterministic strict improvement, two lanes allow none
-- statement:
--   In the lane-pricing model ($v$ as in Section 2.1, $w:[0,1]\to[\underline t,\bar t]$ continuously differentiable, increasing, convex, $0\le\underline t<\bar t<1$, $N\ge2$ lanes, laissez-faire $Q_0=v(1-w(1/N))$): when $N\ge3$ some lane-load vector $m\in\Delta^{N-1}$ makes $F_m=\sum_im_i\delta_{v(1-w(m_i))}$ a strict Pareto improvement over the laissez-faire outcome; when $N=2$ no lane-load vector makes $F_m$ a Pareto improvement.
--
--   Differences from the source:
--   - reading: a mechanism using only deterministic lane assignments → the implementing mechanism of F_m = Σ m_i δ_{v(1−w(m_i))} for some m ∈ Δ^{N−1}; reason: a deterministic assignment of agents to lanes with loads m induces exactly F_m (p. 9); Appendix A.1 (PDF 32–33) proves both clauses for F_m, without MPC randomization
--   - reading: Section 4.1 (p. 18): v continuously differentiable, increasing, concave (range and v(0) = 0 not restated) → IsQualityMap v: v maps ℝ₊ into [0,1], C¹, strictly increasing, concave, v 0 = 0; reason: the lane model is the running example of Section 2 (pp. 6, 9), whose v is Section 2.1's v : ℝ₊ → [0,1] with v(0) = 0 (p. 6); Section 4.1 opens with "Recall" and restates only part of it
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Proposition 1, Section 4.1, p. 18 (proof in Appendix A.1)

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
import Definitions.hex_93.hex_09.Def_ParetoTiers_LaneModel

namespace ParetoTiers

open MeasureTheory

/-- **Proposition 1** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Proposition 1, Section 4.1, p. 18, PDF 19; proof in Appendix A.1). When
`N ≥ 3`, there exists a mechanism using only deterministic lane assignments that strictly
Pareto-improves on the laissez-faire outcome. When `N = 2`, no mechanism using only deterministic
lane assignments can be a Pareto improvement.

**Formalization Note.** The model: types `G` (`TypeDist`), `v` with the standing assumptions of
Section 2.1 (`IsQualityMap`), congestion `w : [0,1] → [t_, t̄]` continuously differentiable,
increasing, convex, `0 ≤ t_ < t̄ < 1` (`LaneCongestion`), `N ≥ 2` lanes. A mechanism using only
deterministic lane assignments is the implementing mechanism of `F_m = Σ_i m_i δ_{v(1 − w(m_i))}` for
a lane-load vector `m ∈ Δ^{N−1}` (no randomization, i.e. not an MPC of `F_m`). The laissez-faire
outcome is `δ_{Q0}` with `Q0 = v(1 − w(1/N))` and zero payments. Both clauses are stated: for
`N ≥ 3` a strict improvement for every type `r ∈ [r_, r̄]`; for `N = 2` no Pareto improvement
(weak for all types, strict on positive `G`-mass) for any `m`. -/
theorem proposition_1 (T : TypeDist) (v w : ℝ → ℝ) (tlo thi : ℝ) (hv : IsQualityMap v)
    (hw : LaneCongestion w tlo thi) (N : ℕ) (hN : 2 ≤ N) :
    (3 ≤ N → ∃ m : Fin N → ℝ, IsLaneLoad N m ∧
      IsStrictPIOver T (laneQ0 v w N) (laneDist v w N m)) ∧
    (N = 2 → ∀ m : Fin N → ℝ, IsLaneLoad N m →
      ¬ IsPIOver T (laneQ0 v w N) (laneDist v w N m)) := by sorry

end ParetoTiers
