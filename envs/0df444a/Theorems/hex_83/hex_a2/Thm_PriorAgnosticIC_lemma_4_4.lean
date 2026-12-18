-- Prove2me | Theorems.hex_83.hex_a2.Thm_PriorAgnosticIC_lemma_4_4
-- name    : PriorAgnosticIC.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:36.296689+00:00
-- url     : https://prove2.me/theorems/83a26ebe-4407-5547-902d-413c58590317
-- title:
--   Lemma 4.4 — $\mathrm{PSReg}_{\mathcal D}\le\mathrm{PReg}_{\mathcal D}+2\rho\Phi(\mathcal D)$ pointwise and in expectation
-- statement:
--   Fix a temporal belief $\mathcal D$ and a reward belief $\mathcal P$ satisfying Assumption 4.2 with parameter $\rho$. For every $\rho$-slow mean sequence $\mu\in([0,1]^A)^T$ and every recommendation sequence, $\mathrm{PSReg}_{\mathcal D}(\Pi_T,\mu)\le\mathrm{PReg}_{\mathcal D}(\Pi_T,\mu)+2\rho\Phi(\mathcal D)$; consequently, for every reward model and algorithm, $E[\mathrm{PSReg}_{\mathcal D}(\Pi_T,\mu)]\le E[\mathrm{PReg}_{\mathcal D}(\Pi_T,\mu)]+2\rho\Phi(\mathcal D)$, the expectation over $\mu\sim\mathcal P$, the rewards and the algorithm's randomness.
--
--   Differences from the source:
--   - generalization: the pointwise inequality for µ ∼ P (P satisfying Assumption 4.2) → the pointwise inequality for every ρ-slow µ ∈ ([0,1]^A)^T and every recommendation sequence; reason: P-almost every µ is ρ-slow, so the Lean clause specializes to the paper's
--   - reading: taking an expectation over P → expectation over µ ∼ P, the rewards ∼ κ(µ) and the algorithm's randomness; reason: the proof: 'taking expectation over algorithm randomness and P'
--   - encoding: Assumption 4.2 for each realization µ in the support of P → P-almost every µ is ρ-slow; reason: the ρ-slow set is closed, so the support condition and the almost-sure condition agree
--   - encoding: given µ, the reward of a on day t is drawn independently each day from a distribution with mean µ_{t,a} → the agent's reward model is a Markov kernel κ sending µ ∈ ([0,1]^A)^T to a product over rounds of laws on [0,1]^A with means µ_t (any such laws); reason: the paper fixes only the means; the kernel quantifies over every choice of laws, measurable in µ so that the expectation over µ ∼ P is defined
--   - encoding: a randomized recommendation algorithm with bandit feedback → behavioural conditionals prob t (past recommendations) (past observed rewards) : a probability vector on A, measurable in the observed rewards; reason: every randomized algorithm induces such conditionals against rewards fixed in advance; measurability makes the expectations over random rewards defined
--   - encoding: a fixed set A of K actions → a finite nonempty type A, K = card A; reason: K = 0 admits no recommendation algorithm; the maxima over a and ϕ need a nonempty A
--   - encoding: rounds t ∈ [T] = {1, …, T} → rounds t : Fin T = {0, …, T−1}; reason: index shift; only differences |t − s| and the order enter
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Lemma 4.4, p. 14 (PDF 14)

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_ac.hex_1e.Def_PriorAgnosticIC_extRegret
import Definitions.hex_bc.hex_5e.Def_PriorAgnosticIC_agentExp
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax
import Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace PriorAgnosticIC

/-- **Lemma 4.4.** Fix a temporal belief `D` and a reward belief `P` satisfying Assumption 4.2
with parameter `ρ`. For every `ρ`-slow mean sequence `µ ∈ ([0,1]^A)^T` and every recommendation
sequence `I`, `PSReg_D(Π_T, µ) ≤ PReg_D(Π_T, µ) + 2ρΦ(D)`; consequently, for every reward model
`κ` and algorithm, `E[PSReg_D(Π_T, µ)] ≤ E[PReg_D(Π_T, µ)] + 2ρΦ(D)` with the expectation over
`µ ∼ P`, the rewards and the algorithm's randomness.

arXiv:2602.20465v1, Lemma 4.4, p. 14 (PDF 14). -/
theorem lemma_4_4 {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ} (ρ : ℝ)
    (D : Fin T → ℝ) (hD : IsTemporalBelief D) (P : Measure (Fin T → A → ℝ))
    (hP : IsRewardBelief P) (h42 : Assumption42 P ρ) :
    (∀ μ : Fin T → A → ℝ, (∀ t a, μ t a ∈ Set.Icc (0 : ℝ) 1) → IsRhoSlow μ ρ →
      ∀ I : Fin T → A, pseudoSwapRegret D μ I ≤ pseudoRegret D μ I + 2 * ρ * phiD D) ∧
    ∀ (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ)) (alg : BanditAlg A), IsRewardModel κ →
      agentExp alg P κ (fun μ _ I => pseudoSwapRegret D μ I) ≤
        agentExp alg P κ (fun μ _ I => pseudoRegret D μ I) + 2 * ρ * phiD D := by sorry

end PriorAgnosticIC
