-- Prove2me | Theorems.hex_5f.hex_2c.Thm_PriorAgnosticIC_lemma_4_2
-- name    : PriorAgnosticIC.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:17.542073+00:00
-- url     : https://prove2.me/theorems/5f2c7fb7-ee0b-5fbf-ab16-6fb1f8408eb2
-- title:
--   Lemma 4.2 — pseudo-regret is at most realized regret plus $2\sqrt{2W_2(\mathcal D)\ln(2K/\delta)}$ w.p. $1-\delta$, and in expectation plus $2\sqrt{2W_2(\mathcal D)\ln(2K)}$
-- statement:
--   Fix a temporal belief $\mathcal D$, $K=|A|$, $W_2(\mathcal D)=\sum_t\mathcal D(t)^2$, a mean sequence $\mu$, rewards $\tilde u_t$ drawn independently across rounds from laws on $[0,1]^A$ with means $\mu_t$, and the hypothetical transcript $\tilde\Pi_T$ of an algorithm run compliantly on them. Then for every $\delta\in(0,1)$, with probability at least $1-\delta$, $\mathrm{PReg}_{\mathcal D}(\tilde\Pi_T,\mu)\le\mathrm{Reg}_{\mathcal D}(\tilde\Pi_T)+2\sqrt{2W_2(\mathcal D)\ln(2K/\delta)}$, and $E[\mathrm{PReg}_{\mathcal D}(\tilde\Pi_T,\mu)]\le E[\mathrm{Reg}_{\mathcal D}(\tilde\Pi_T)]+2\sqrt{2W_2(\mathcal D)\ln(2K)}$; probability and expectation are over the rewards and the algorithm's randomness jointly.
--
--   Differences from the source:
--   - reading: probability and expectation 'taken over the algorithm's randomness' → probability and expectation over the joint law of the simulated rewards and the algorithm's randomness; reason: PReg is about µ and Reg about ũ; with ũ fixed the statement is false; the proof's martingale is over the rewards (p. 13: 'for a fixed µ, ũ_t is independent of F_{t−1}')
--   - encoding: a reward sequence generated according to µ → ũ_t ∼ ν_t independent across rounds (product measure), each ν_t a law on [0,1]^A with mean µ_t; reason: the paper's reward model with every choice of laws
--   - encoding: with probability at least 1 − δ → the expectation of the indicator of the event is at least 1 − δ; reason: probability of an event = expectation of its indicator
--   - encoding: a randomized recommendation algorithm with bandit feedback → behavioural conditionals prob t (past recommendations) (past observed rewards) : a probability vector on A, measurable in the observed rewards; reason: every randomized algorithm induces such conditionals against rewards fixed in advance; measurability makes the expectations over random rewards defined
--   - encoding: a fixed set A of K actions → a finite nonempty type A, K = card A; reason: K = 0 admits no recommendation algorithm; the maxima over a and ϕ need a nonempty A
--   - encoding: rounds t ∈ [T] = {1, …, T} → rounds t : Fin T = {0, …, T−1}; reason: index shift; only differences |t − s| and the order enter
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Lemma 4.2, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_ac.hex_1e.Def_PriorAgnosticIC_extRegret
import Definitions.hex_bc.hex_5e.Def_PriorAgnosticIC_agentExp
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax

set_option autoImplicit false

open MeasureTheory

namespace PriorAgnosticIC

/-- **Lemma 4.2.** Fix a temporal belief `D`, a mean sequence `µ`, rewards `ũ_t ∼ ν_t` drawn
independently across rounds with values in `[0,1]^A` and means `µ_t`, and an algorithm run
compliantly on them (hypothetical transcript `Π̃_T`). With `K = |A|` and `W_2(D) = Σ_t D(t)²`,
(i) for every `δ ∈ (0,1)`, with probability at least `1 − δ`,
`PReg_D(Π̃_T, µ) ≤ Reg_D(Π̃_T) + 2√(2 W_2(D) ln(2K/δ))`; and
(ii) `E[PReg_D(Π̃_T, µ)] ≤ E[Reg_D(Π̃_T)] + 2√(2 W_2(D) ln(2K))`,
probabilities and expectations over the rewards and the algorithm's randomness jointly.

arXiv:2602.20465v1, Lemma 4.2, p. 12 (PDF 12). -/
theorem lemma_4_2 {A : Type*} [Fintype A] [Nonempty A] {T : ℕ} (D : Fin T → ℝ)
    (hD : IsTemporalBelief D) (μ : Fin T → A → ℝ) (ν : Fin T → ProbabilityMeasure (A → ℝ))
    (hν : IsRewardLaw μ ν) (alg : BanditAlg A) :
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      1 - δ ≤ transcriptExp alg ν (fun u I =>
        if pseudoRegret D μ I ≤ extRegret D u I +
            2 * Real.sqrt (2 * W2 D * Real.log (2 * (Fintype.card A : ℝ) / δ))
        then 1 else 0)) ∧
    transcriptExp alg ν (fun _ I => pseudoRegret D μ I) ≤
      transcriptExp alg ν (fun u I => extRegret D u I) +
        2 * Real.sqrt (2 * W2 D * Real.log (2 * (Fintype.card A : ℝ))) := by sorry

end PriorAgnosticIC
