-- Prove2me | Theorems.hex_aa.hex_f9.Thm_ParetoTiers_proposition_3
-- name    : ParetoTiers.proposition_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:01.704606+00:00
-- url     : https://prove2.me/theorems/aaf93905-5c9c-55c2-b9d0-6302d825957d
-- title:
--   Proposition 3 — public provision: every Pareto improvement has at least three quality levels, and three suffice
-- statement:
--   In the public-provision model ($v:[0,1]\to[0,1]$ continuously differentiable, increasing, strictly concave, $v(0)=0$, $q_0\in(0,1)$, $\mathcal F=\{F\in\Delta([0,v(1)]):E_F[v^{-1}(Q)]\le q_0\}$, benchmark $Q_0=v(q_0)$): every $F\in\mathcal F$ that is a Pareto improvement over $\delta_{Q_0}$ has $|\mathrm{supp}(F)|\ge3$, and some $F\in\mathcal F$ with $|\mathrm{supp}(F)|=3$ is a strict Pareto improvement.
--
--   Differences from the source:
--   - reading: Section 4.3: v : [0,1] → [0,1] C¹, increasing, strictly concave (no v(0) = 0 stated) → IsProvisionQuality v also requires v 0 = 0; reason: v(0) = 0 is the standing assumption of Section 2.1 (p. 6); it makes v⁻¹ defined on all of [0, v(1)], the range of Q in Δ([0, v(1)]), so the feasible set E_F[v⁻¹(Q)] ≤ q0 is well defined
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Proposition 3, Section 4.3, p. 22 (proof in Appendix A.3)

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
import Definitions.hex_b6.hex_08.Def_ParetoTiers_PublicProvision

namespace ParetoTiers

open MeasureTheory

/-- **Proposition 3** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Proposition 3, Section 4.3, p. 22, PDF 23; proof in Appendix A.3). Any Pareto
improvement over the equity benchmark must offer at least three levels of expected quality.
Moreover, there exists a strict Pareto improvement that offers three levels of expected quality.

**Formalization Note.** The model: `v : [0,1] → [0,1]` continuously differentiable, increasing,
strictly concave, with Section 2.1's `v(0) = 0` (`IsProvisionQuality`), capacity `q0 ∈ (0,1)`, the
feasible set `{F ∈ Δ([0, v(1)]) : E_F[v⁻¹(Q)] ≤ q0}` (`provisionFeasible`) and the equity benchmark
of uniform provision, `Q0 = v(q0)`. "Levels of expected quality" are tiers, `|supp F|`. Both clauses
are stated: every feasible Pareto improvement has `|supp F| ≥ 3` (an infinite support counts as
`≥ 3`), and some feasible `F` with `|supp F| = 3` is a strict Pareto improvement. -/
theorem proposition_3 (T : TypeDist) (v : ℝ → ℝ) (hv : IsProvisionQuality v) (q0 : ℝ)
    (hq0 : q0 ∈ Set.Ioo 0 1) :
    (∀ F ∈ provisionFeasible v q0, IsPIOver T (v q0) F → 3 ≤ numTiers F) ∧
    (∃ F ∈ provisionFeasible v q0, numTiers F = 3 ∧ IsStrictPIOver T (v q0) F) := by sorry

end ParetoTiers
