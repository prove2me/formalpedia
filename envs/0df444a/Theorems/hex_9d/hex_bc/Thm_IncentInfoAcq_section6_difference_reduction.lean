-- Prove2me | Theorems.hex_9d.hex_bc.Thm_IncentInfoAcq_section6_difference_reduction
-- name    : IncentInfoAcq.section6_difference_reduction
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:41.634948+00:00
-- url     : https://prove2.me/theorems/9dbcb6be-55f0-5ae5-ae7b-fee27b4af380
-- title:
--   Section 6 reduction to difference transfers (Appendix B) — general transfers do not lower the minimum implementation cost
-- statement:
--   Fix a measurable $A$ with $0 < |A| < \infty$, a cost $c \in \mathcal C$, and a positive target $\bar\lambda$ implemented by a general transfer rule $t(\theta, a)$ (IC and IR with the $A$-averaged expected transfer). The Lemma 4 construction at $\bar\lambda$ gives an admissible difference transfer $\tilde t$ with $\hat E(\bar\lambda;\tilde t) = E(\bar\lambda;t)$ and $\hat E(\mu;\tilde t) \le E(\mu;t)$ for all $\mu \ge 0$; consequently $\bar\lambda$ maximizes $\hat E(\mu;\tilde t) - c(\mu)$. Under increasing elasticity below 1, the cutoff $z_{\bar\lambda}/\bar\lambda$ constructed in the sufficiency proof of Theorem 3 implements the same target, induces truthful reporting, and has expected payment no greater than $E(\bar\lambda;t)$.
--
--   Differences from the source:
--   - encoding: 'the cutoff constructed in that proof' → cutoff (z_λ̄/λ̄) with z_λ̄ the least z ≥ 0 with H(z) = λ̄c′(λ̄) (attained); reason: the proof's construction d* = z_λ̄/λ̄ (Step 2, p. 60)
--   - encoding: 'implements the same target' → FeasibleFor5 ϕ c λ̄ (cutoff (z_λ̄/λ̄)) (IC as argmax membership, IR); reason: implementation in Section 6 is argmax membership (footnote 24)
--   - encoding: transfer t(θ, a) with a ↦ t(y + a, a) equicontinuous and t(θ, θ + x) → 0 uniformly in θ (Appendix B, p. 36) → IsGeneralTransfer: jointly measurable, [0, 1]-valued, Equicontinuous (fun y a => t (y + a) a), and ∀ ε > 0, ∃ K, ∀ θ x, K < |x| → t θ (θ + x) < ε; reason: measurability makes the integrals meaningful; the rest is the printed assumption
--   - encoding: E(λ; t) = (1/|A|) ∫_{s ∈ A} max_a ∫ t(θ′, a) φ(θ′; s, λ) dθ′ ds for a measurable A, 0 < |A| < ∞ (p. 38) → EA ϕ A t λ with the inner maximum as a supremum (attained by Lemma 3) and EA = 0 at λ = 0; reason: same value; E(0; t) = 0 as in footnote 12, the zero-precision signal being uninformative
--   - encoding: C = {c ∈ C¹([0, ∞)) : c(0) = 0, c nondecreasing and convex} (Assumption 1) → CostClassC c: ContDiffOn ℝ 1 c [0, ∞), c 0 = 0, MonotoneOn and ConvexOn on [0, ∞); reason: c : ℝ → ℝ used on [0, ∞) only; C¹ on the closed half-line is one-sided at 0
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Appendix B, p. 40

import Mathlib
import Definitions.hex_97.hex_66.Def_IncentInfoAcq_Implementation
import Definitions.hex_e2.hex_73.Def_IncentInfoAcq_GeneralTransfer
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Section 6 reduction to difference transfers** (arXiv:2410.13978v5, Appendix B, p. 40). Fix a
positive target `λ̄` implemented by a transfer rule `t(θ, a)`, with expected transfers averaged over
a measurable `A`, `0 < |A| < ∞`. The Lemma 4 construction at `λ̄` gives a difference transfer `t̃`
with `Ê(λ̄; t̃) = E(λ̄; t)` and `Ê(µ; t̃) ≤ E(µ; t)` for all `µ ≥ 0`; consequently `λ̄` maximizes
`Ê(µ; t̃) − c(µ)`. Under increasing elasticity below 1, the cutoff constructed in the sufficiency
proof of Theorem 3 (`z_λ̄/λ̄`) implements the same target, induces truthful reporting, and has an
expected payment no greater than `E(λ̄; t)`. -/
theorem section6_difference_reduction (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (A : Set ℝ)
    (hA : MeasurableSet A) (hA0 : 0 < MeasureTheory.volume A) (hA1 : MeasureTheory.volume A < ⊤)
    (c : ℝ → ℝ) (hc : CostClassC c) (lbar : ℝ) (hl : 0 < lbar) (t : ℝ → ℝ → ℝ)
    (ht : IsGeneralTransfer t) (hIC : IsBestPrecision (EA ϕ A t) c lbar)
    (hIR : 0 ≤ EA ϕ A t lbar - c lbar) :
    (∃ tt : ℝ → ℝ, IsAdmissible tt ∧ Ehat ϕ lbar tt = EA ϕ A t lbar ∧
      (∀ μ, 0 ≤ μ → Ehat ϕ μ tt ≤ EA ϕ A t μ) ∧ IsBestPrecision (fun μ => Ehat ϕ μ tt) c lbar) ∧
    (IncreasingElasticityBelow ϕ →
      ∃ z : ℝ, IsLeast {z | 0 ≤ z ∧ Hfun ϕ z = lbar * derivWithin c (Set.Ici 0) lbar} z ∧
        FeasibleFor5 ϕ c lbar (cutoff (z / lbar)) ∧ IsTruthful ϕ lbar (cutoff (z / lbar)) ∧
        E ϕ lbar (cutoff (z / lbar)) ≤ EA ϕ A t lbar) := by sorry

end IncentInfoAcq
