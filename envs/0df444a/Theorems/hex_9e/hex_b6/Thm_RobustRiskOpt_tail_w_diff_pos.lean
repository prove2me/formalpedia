-- Prove2me | Theorems.hex_9e.hex_b6.Thm_RobustRiskOpt_tail_w_diff_pos
-- name    : RobustRiskOpt.tail_w_diff_pos
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-10-30T19:42:43.688124+00:00
-- url     : https://prove2.me/theorems/9eb6b18a-71bb-422f-a67d-a464ca9a6e5b
-- title:
--   p.29 — under continuity of the quantile, the tail events of $w$ and $g_X$ differ
-- statement:
--   Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space, $n\ge1$, $p\in(0,1)$, and let $X$ be an $n$-dimensional random vector with law $\mu_X$. Let $v:\mathbb R^n\to\mathbb R\cup\{-\infty\}$ and $w:\mathbb R^n\to\mathbb R$ be measurable, let $\gamma:\mathbb R^n\to(0,\infty)$ be measurable, let $x_0\in\mathbb R$, and let $\mathcal G$ be the admissible set (7). Suppose that Assumptions G and V hold for $\rho=\mathrm{VaR}_p$.
--
--   Let $g_X\in\mathcal G_X(\rho)$ be an optimizer. Let $A$ be a $p$-tail event of $g_X$ and $A'$ a $p$-tail event of $w$. If the quantile function of $g_X(X)$ is continuous at $p$, then
--
--   $$
--   \alpha:=\mu_X(A'\setminus A)\in(0,1-p].
--   $$
--
--   This is the step that uses the second inequality of Assumption V, $\rho(X;\mathcal G)<\rho(w(X))$.
--
--   Differences from the source:
--   - reading: the budget E[g(X)γ(X)] ⩾ x0 of (7), for which the paper does not say what happens when γg is not integrable → budget is the extended-value expectation E[(γg)₊] − E[(γg)₋] in EReal: the value +∞ is feasible and an undefined difference is ⊥, hence infeasible; reason: the function ĝ = g_X 1_{Aᶜ} + w 1_A of the proof, p.29, must stay in 𝒢 and need not be integrable, since Assumption G does not bound E[γ(X)|w(X)|]; an integrable-only reading breaks that step
--   - generalization: the probability space (Ω, F, P) is atomless (§2.1, p.5) → no atomlessness hypothesis on Ω; reason: it follows from the density of X in Assumption G, so the printed setting is a special case
--   - generalization: γ is bounded from above (Assumption V) → γ is bounded above μ_X-almost everywhere; reason: the printed pointwise bound implies it; the proof takes all inequalities μ_X-a.s. (p.28)
--   - generalization: the proof normalizes E[γ(X)] = 1 (p.28) → no normalization of γ; reason: the normalized case is a special case, and rescaling γ does not change the problem
--   - encoding: μ_X has a positive density on its support, which is a convex subset of ℝⁿ → μ_X and Lebesgue measure restricted to a convex set S are mutually absolutely continuous; reason: the density is positive a.e. on S and zero a.e. off S; a convex set and its closure differ by a null set, so the instances are the same
--   - encoding: v has values in ℝ ∪ {−∞} → v has values in EReal; reason: the value +∞ is excluded by 𝒢 ≠ ∅, since v ⩽ g < +∞ pointwise
--   - encoding: ρ(g(X)) and ρ(X; 𝒢) are extended real numbers → they are EReal-valued, VaR_p being the cast of the real VaR and the infimum being taken in EReal; reason: same values; a real infimum over 𝒢 could be a junk value
--   - encoding: ℝⁿ with the Euclidean norm, n a positive integer → EuclideanSpace ℝ (Fin n) with 0 < n; reason: same space and norm
--   - encoding: the quantile function of g_X(X) is continuous at p → every c > VaR_p(g_X(X)) exceeds VaR_q(g_X(X)) for some q ∈ (p, 1); reason: q ↦ VaR_q is nondecreasing and left-continuous, so continuity at p is this right-continuity
-- source:
--   Embrechts–Schied–Wang, Robustness in the Optimization of Risk Measures, arXiv:1809.09268v3, 11 Feb 2021, proof of Theorem 1, p.29

import Mathlib
import Definitions.hex_a1.hex_03.Def_ESAxioms_Characterization_Setting
import Definitions.hex_ee.hex_88.Def_RobustRiskOpt_Admissible
import Definitions.hex_54.hex_06.Def_RobustRiskOpt_Assumptions

open MeasureTheory

namespace RobustRiskOpt

open ESAxioms.Characterization

/-- p.29, in the proof of Theorem 1 (Embrechts–Schied–Wang, arXiv:1809.09268v3): if the quantile
function of `g_X(X)` is continuous at `p`, then a `p`-tail event `A′` of `w` and a `p`-tail event
`A` of `g_X` differ on a set of positive mass: `α := μ_X(A′ \ A) ∈ (0, 1 − p]`.

**Formalization Note** The quantile function `q ↦ VaR_q` is nondecreasing and left-continuous, so
continuity at `p` is right-continuity at `p`, written with an `∃ q` above `p`. -/
theorem tail_w_diff_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (X : Ω → E n) (hX : Measurable X)
    (v : E n → EReal) (w γ : E n → ℝ) (x₀ : ℝ) (hv : Measurable v) (hw : Measurable w)
    (hγ : Measurable γ) (hγpos : ∀ x, 0 < γ x) (hG : AssumptionG P X v w γ x₀)
    (hV : AssumptionV P p X v w γ x₀)
    (g : E n → ℝ)
    (hg : g ∈ optimizers (varObj P p) X (admissible P X v w γ x₀))
    (A A' : Set (E n)) (hA : IsPTailEvent (P.map X) p g A)
    (hA' : IsPTailEvent (P.map X) p w A')
    (hcont : ∀ c, VaR P p (g ∘ X) < c → ∃ q ∈ Set.Ioo p 1, VaR P q (g ∘ X) < c) :
    0 < (P.map X).real (A' \ A) ∧ (P.map X).real (A' \ A) ≤ 1 - p := by sorry

end RobustRiskOpt
