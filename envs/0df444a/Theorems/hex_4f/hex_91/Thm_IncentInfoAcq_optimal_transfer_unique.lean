-- Prove2me | Theorems.hex_4f.hex_91.Thm_IncentInfoAcq_optimal_transfer_unique
-- name    : IncentInfoAcq.optimal_transfer_unique
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:44.749927+00:00
-- url     : https://prove2.me/theorems/4f9166a2-c199-5a6e-9e8e-d9ee7390609d
-- title:
--   Uniqueness of the optimal transfer (Section 4, footnote 20) — under strictly increasing elasticity above 1, $C^1$ cost and interior optimum, the optimal transfer is a unique cutoff
-- statement:
--   Suppose $\varphi$ satisfies strictly increasing elasticity above 1, the cost function is continuously differentiable, and the optimal precision is an interior solution (some admissible transfer induces a positive precision). Then there is a cutoff $d \ge 0$ whose cutoff transfer is optimal, and every optimal transfer equals it almost everywhere: the optimal transfer is unique and is a cutoff transfer.
--
--   Differences from the source:
--   - reading: there is a unique solution, which must be a cutoff transfer → ∃ d ≥ 0, cutoff d optimal and every optimal t equals cutoff d almost everywhere; reason: transfers that agree almost everywhere induce the same expected transfers, so uniqueness can only hold up to a.e. equality
--   - reading: the optimal precision is an interior solution (not 0 or +∞, footnote 27) → some admissible transfer induces a positive precision; reason: precisions are finite reals in [0, ∞) here, so interiority is a positive optimal precision
--   - reading: strictly increasing after the cross (footnote 21) → StrictMonoOn η [x0, ∞) in EReal, η = +∞ off the support; reason: the literal reading of the footnote with Definition 1's η; it excludes densities with bounded support, where η is constant (+∞) beyond the support
--   - reading: 'every cost function', with λ(t) = max[argmax E(·; t) − c(·)] presupposed to exist (footnote 18, p. 12; p. 15) → costs with WellPosed ϕ c: for every admissible t, argmax_{λ ≥ 0} E(λ; t) − c(λ) has a largest element; reason: the paper's presupposition; read literally the result fails for c ≡ 0 and Gaussian ϕ (E(·; d) = 2Φ(λd) − 1 increases strictly to 1, so no transfer has an optimal precision and no transfer is optimal); it covers footnote 18's sufficient conditions and every test cost of the necessity proof (increasing, convex, C¹, tending to +∞)
--   - encoding: the cost function is continuously differentiable (assumption 2, p. 14), as a function of the precision λ ∈ [0, ∞) → c : ℝ → ℝ with ContDiffOn ℝ 1 c [0, ∞) (no separate lower-semicontinuity binder, since C¹ implies it); reason: precisions are nonnegative; the values of c at negative arguments are never used
--   - encoding: transfers valued through a utility u, strictly increasing with u(0) = 0, u(1) = 1 (p. 9) → transfers paid in utils (u = id); reason: p. 10: equivalent and without loss of generality; the statement for a general u is this one after t ↦ u ∘ t
--   - encoding: transfer t : ℝ → [0, 1] of θ − a with lim_{x→±∞} t(x) = 0 (p. 9) → IsAdmissible t: measurable, [0, 1]-valued, Tendsto t (cocompact ℝ) (𝓝 0); reason: measurability makes expected transfers integrals; the cocompact limit is the limit at ±∞
--   - encoding: E(λ; t) = max_a ∫ t(θ′ − a) φ(θ′; s, λ) dθ′, E(0; t) = 0 (p. 10, footnote 12) → E ϕ λ t: supremum over report displacements b = a − s of ∫ t(x − b) φ(x; 0, λ) dx (a set in [0, 1]), 0 for λ ≤ 0; reason: the value does not depend on s (footnote 14) and the maximum is attained (Lemma 5), so it is the supremum
--   - encoding: optimal transfer: solves problem (1) and induces truthful reporting (p. 12) → IsOptimal: admissible, λ(t′) ≤ λ(t) for every admissible t′, and the zero report displacement is optimal at λ(t); reason: problem (1) maximizes λ under IC and IR, with the principal's tie-break λ(t) = max argmax (p. 15); when no transfer induces positive precision every transfer is optimal (footnote 26, p. 45)
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Section 4, p. 14, footnotes 20–21; proof pp. 49–51

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Uniqueness of the optimal transfer** (arXiv:2410.13978v5, Section 4, p. 14, footnotes 20–21;
proof pp. 49–51). If `ϕ` satisfies strictly increasing elasticity above 1, the cost function is
continuously differentiable and the optimal precision is an interior solution, the optimal transfer
is unique (up to almost-everywhere equality) and is a cutoff transfer.

**Formalization Note** "Interior" is a positive optimal precision (precisions are finite reals); the
agent's problem is well posed as in Theorem 1. -/
theorem optimal_transfer_unique (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ)
    (hS : StrictlyIncreasingElasticityAbove ϕ) (c : ℝ → ℝ) (hC1 : ContDiffOn ℝ 1 c (Set.Ici 0))
    (hwp : WellPosed ϕ c) (hint : ∃ t, IsAdmissible t ∧ 0 < inducedPrecision ϕ c t) :
    ∃ d, 0 ≤ d ∧ IsOptimal ϕ c (cutoff d) ∧
      ∀ t, IsOptimal ϕ c t → t =ᵐ[MeasureTheory.volume] cutoff d := by sorry

end IncentInfoAcq
