-- Prove2me | Theorems.hex_bd.hex_df.Thm_PriorAgnosticIC_lemma_4_3
-- name    : PriorAgnosticIC.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:24.541893+00:00
-- url     : https://prove2.me/theorems/bddf4e55-3e90-55a7-99f6-b790815744ed
-- title:
--   Lemma 4.3 — expected weighted swap gain under the means equals that under the rewards and is at most $E[\mathrm{SReg}_{\mathcal D}]$
-- statement:
--   Fix a temporal belief $\mathcal D$, a mean sequence $\mu$, rewards $\tilde u_t$ independent across rounds with values in $[0,1]^A$ and means $\mu_t$, and the hypothetical transcript of an algorithm run compliantly on them. For every fixed swap function $\phi:A\to A$, $E[\sum_t\mathcal D(t)(\mu_{t,\phi(\tilde I_t)}-\mu_{t,\tilde I_t})]=E[\sum_t\mathcal D(t)(\tilde u_{t,\phi(\tilde I_t)}-\tilde u_{t,\tilde I_t})]\le E[\mathrm{SReg}_{\mathcal D}(\tilde\Pi_T)]$.
--
--   Differences from the source:
--   - reading: E[·] (unspecified; proof: 'taking expectation over algorithm randomness') → expectation over the joint law of the simulated rewards and the algorithm's randomness; reason: the equality is false for fixed rewards; the proof conditions on F_{t−1} and averages over ũ_t
--   - encoding: a (random) reward sequence generated according to µ → ũ_t ∼ ν_t independent across rounds, each ν_t a law on [0,1]^A with mean µ_t; reason: the paper's reward model with every choice of laws
--   - encoding: a randomized recommendation algorithm with bandit feedback → behavioural conditionals prob t (past recommendations) (past observed rewards) : a probability vector on A, measurable in the observed rewards; reason: every randomized algorithm induces such conditionals against rewards fixed in advance; measurability makes the expectations over random rewards defined
--   - encoding: a fixed set A of K actions → a finite nonempty type A, K = card A; reason: K = 0 admits no recommendation algorithm; the maxima over a and ϕ need a nonempty A
--   - encoding: rounds t ∈ [T] = {1, …, T} → rounds t : Fin T = {0, …, T−1}; reason: index shift; only differences |t − s| and the order enter
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Lemma 4.3, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_ac.hex_1e.Def_PriorAgnosticIC_extRegret
import Definitions.hex_bc.hex_5e.Def_PriorAgnosticIC_agentExp

set_option autoImplicit false

open MeasureTheory

namespace PriorAgnosticIC

/-- **Lemma 4.3.** Fix a temporal belief `D`, a mean sequence `µ`, rewards `ũ_t ∼ ν_t`
independent across rounds with values in `[0,1]^A` and means `µ_t`, and the hypothetical
transcript of an algorithm run compliantly on them. For every fixed swap function `ϕ : A → A`,
`E[Σ_t D(t)(µ_{t,ϕ(Ĩ_t)} − µ_{t,Ĩ_t})] = E[Σ_t D(t)(ũ_{t,ϕ(Ĩ_t)} − ũ_{t,Ĩ_t})] ≤ E[SReg_D(Π̃_T)]`.

arXiv:2602.20465v1, Lemma 4.3, p. 13 (PDF 13; restated with proof p. 25). -/
theorem lemma_4_3 {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (D : Fin T → ℝ) (hD : IsTemporalBelief D) (μ : Fin T → A → ℝ)
    (ν : Fin T → ProbabilityMeasure (A → ℝ)) (hν : IsRewardLaw μ ν) (alg : BanditAlg A)
    (ϕ : A → A) :
    transcriptExp alg ν (fun _ I => ∑ t, D t * (μ t (ϕ (I t)) - μ t (I t))) =
        transcriptExp alg ν (fun u I => ∑ t, D t * (u t (ϕ (I t)) - u t (I t))) ∧
      transcriptExp alg ν (fun u I => ∑ t, D t * (u t (ϕ (I t)) - u t (I t))) ≤
        transcriptExp alg ν (fun u I => swapRegret D u I) := by sorry

end PriorAgnosticIC
