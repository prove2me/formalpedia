-- Prove2me | Theorems.hex_94.hex_00.Thm_PriorAgnosticIC_lemma_4_6
-- name    : PriorAgnosticIC.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:14.265782+00:00
-- url     : https://prove2.me/theorems/940008a1-a111-5b14-8403-a2999613843d
-- title:
--   Lemma 4.6 — every action is recommended with probability at least $\alpha(1-(R+2\sqrt{2W_2\ln 2K}+2\rho\Phi)/\Delta)$
-- statement:
--   Let an agent's beliefs $(\mathcal P,\mathcal D)$ satisfy Assumptions 4.1 and 4.2 with $(\alpha,\Delta,\rho)$, $\alpha,\Delta>0$, and let all agents comply. For every algorithm with expected $\mathcal D$-weighted external regret $R$ and every action $a$, $\Pr(I_\tau=a\mid\sigma^*_{-i})\ge\alpha\big(1-(R+2\sqrt{2W_2(\mathcal D)\ln(2K)}+2\rho\Phi(\mathcal D))/\Delta\big)$.
--
--   Differences from the source:
--   - generalization: A guarantees expected D_i-weighted external regret (the environment may be an adaptive adversary, p. 5) → the expected D_i-weighted external regret of compliant play is at most R_i against every reward sequence u ∈ ([0,1]^A)^T fixed in advance; reason: a weaker hypothesis: a guarantee against adaptive adversaries implies it, so the Lean theorem specializes to the paper's
--   - reading: Pr(I_τ = a | σ*_{−i}) → E[Σ_t D(t) 1[Ĩ_t = a]] over µ ∼ P, rewards ∼ κ(µ) and the algorithm's randomness (τ ∼ D independent); reason: the proof's E[N_a], p. 26
--   - encoding: Assumption 4.2 for each realization µ in the support of P → P-almost every µ is ρ-slow; reason: the ρ-slow set is closed, so the support condition and the almost-sure condition agree
--   - encoding: given µ, the reward of a on day t is drawn independently each day from a distribution with mean µ_{t,a} → the agent's reward model is a Markov kernel κ sending µ ∈ ([0,1]^A)^T to a product over rounds of laws on [0,1]^A with means µ_t (any such laws); reason: the paper fixes only the means; the kernel quantifies over every choice of laws, measurable in µ so that the expectation over µ ∼ P is defined
--   - encoding: a randomized recommendation algorithm with bandit feedback → behavioural conditionals prob t (past recommendations) (past observed rewards) : a probability vector on A, measurable in the observed rewards; reason: every randomized algorithm induces such conditionals against rewards fixed in advance; measurability makes the expectations over random rewards defined
--   - encoding: a fixed set A of K actions → a finite nonempty type A, K = card A; reason: K = 0 admits no recommendation algorithm; the maxima over a and ϕ need a nonempty A
--   - encoding: gap_{µ,D}(a) = min_{b≠a} E_D[µ_{t,a} − µ_{t,b}] (an empty minimum when K = 1) → Finset.inf over b ≠ a in WithTop ℝ, which is +∞ when a is the only action; reason: the empty minimum is read as +∞; for K = 1 Assumption 4.1 then reads α ≤ 1 and the conclusion is trivial (σ'(a) = a), and no instance with K ≥ 2 changes
--   - encoding: rounds t ∈ [T] = {1, …, T} → rounds t : Fin T = {0, …, T−1}; reason: index shift; only differences |t − s| and the order enter
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Lemma 4.6, p. 16 (PDF 16)

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_98.hex_09.Def_PriorAgnosticIC_ExtRegretGuarantee
import Definitions.hex_d8.hex_4d.Def_PriorAgnosticIC_IsApproxICAgent
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax
import Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace PriorAgnosticIC

/-- **Lemma 4.6.** Let an agent's beliefs `(P, D)` satisfy Assumptions 4.1 and 4.2 with
`(α, Δ, ρ)`, `α, Δ > 0`, let `κ` be her reward model, and let `alg` guarantee expected `D`-weighted
external regret `R`. Then under compliant play, for every action `a`,
`Pr(I_τ = a | σ*_{−i}) ≥ α (1 − (R + 2√(2 W_2(D) ln(2K)) + 2ρΦ(D)) / Δ)`.

arXiv:2602.20465v1, Lemma 4.6, p. 16 (PDF 16; restated with proof p. 25-26). -/
theorem lemma_4_6 {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (α Δ ρ : ℝ) (hα : 0 < α) (hΔ : 0 < Δ)
    (P : Measure (Fin T → A → ℝ)) (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (D : Fin T → ℝ) (hP : IsRewardBelief P) (hκ : IsRewardModel κ) (hD : IsTemporalBelief D)
    (h41 : Assumption41 P D α Δ) (h42 : Assumption42 P ρ)
    (alg : BanditAlg A) (R : ℝ) (hR : ExtRegretGuarantee alg D R) (a : A) :
    α * (1 - (R + 2 * Real.sqrt (2 * W2 D * Real.log (2 * (Fintype.card A : ℝ))) +
        2 * ρ * phiD D) / Δ) ≤ recProb alg P κ D a := by sorry

end PriorAgnosticIC
