-- Prove2me | Theorems.hex_6e.hex_ce.Thm_SelectiveDisclosure_example_section_3_2_v2
-- name    : SelectiveDisclosure.example_section_3_2_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T21:07:14.453749+00:00
-- url     : https://prove2.me/theorems/6ece36b1-fcda-5c47-9f61-4e6fba9703dd
-- title:
--   Example (Section 3.2) — A = {0, 2, 3, 7/2}, π₀ = 3/8, two types: the printed profile is a PEBE attaining V̄(π₀) = 5/2 (corrected: naive off-path beliefs only after a disclosed additional outcome)
-- statement:
--   Let $\Theta=\{\theta_0,\theta_1\}$ (belief = probability of $\theta_1$), $A=\{0,2,3,7/2\}$, $u^s(a)=a$, and let $u^r$ be any receiver payoff whose optimal actions are $0$ on $[0,1/4]$, $2$ on $[1/4,1/2]$, $3$ on $[1/2,3/4]$, $7/2$ on $[3/4,1]$. Let $\pi_0(\theta_1)=3/8$, $p(0)=1/3$, $p(1)=2/3$. Then $\overline V(\pi_0)=5/2$, and there is a PEBE with sender payoff $5/2$ in which the initial experiment is uninformative; after every initial outcome type 1 conducts an experiment $\sigma$ whose outcome $s$ has probability $1$ under $\theta_1$ and $3/5$ under $\theta_0$ and discloses it only if the outcome is $s$; the receiver's posterior on $\theta_1$ is $1/2$ at on-path information sets with one disclosed outcome and $1/4$ at on-path information sets with none; and at every off-path information set with one disclosed additional outcome the receiver's posterior equals the naive belief.
--
--   Differences from the source:
--   - reading: a mixed sender strategy is "a distribution of their pure strategies" (p. 6) → SenderStrategy: behavioural strategies, a countably supported distribution (PMF) at each sender information set; reason: the sender has perfect recall (Kuhn); the proofs of Lemma 1 (p. 26) and Theorem 2 (p. 28) pick "any pure strategy that is used by type t with positive probability", which presupposes atoms, and Bayes rule on the path (p. 7) is defined only for countably supported play
--   - encoding: a CPS ν(·|·) on all subsets of the (uncountable) set of terminal nodes, each ν(·|Ω₀) "a probability distribution on Ω₀" (footnote 8; Appendix A, Definition 3) → IsCPS: each conditional ν(·|B), B ⊆ Ω nonempty, is a countably supported distribution (PMF) on the feasible plays, with the chain rule; the receiver's final move is not part of the play; reason: the paper leaves the measure theory open; Lemma 2's proof aggregates node-by-node conditions over an information set, which is valid for countably supported conditionals; the receiver moves last and every result uses only beliefs at the receiver's and the sender's decision nodes
--   - reading: a successor node (x, a, s) for every signal s ∈ S, and every type t ∈ ℕ (Appendix A; footnote 8: "Ω is the set of feasible terminal nodes") → Play.Feasible: a play exists only if p(t) > 0, at most t additional experiments were run, every realized outcome has positive probability in the play's state, and the disclosed indices lie in {1, …, k−1}; reason: Lemma 2.2 needs it: with zero-probability successors, a history whose outcomes are impossible in every state (one in θ₀, another in θ₁) lets condition 3 put any belief on its nodes, so a receiver could believe a state outside supp(π̂_h); Lemma 2.3's proof ("for every x ∈ h, t(x) = n") uses that types outside supp(p) are absent
--   - encoding: "the sender's payoff" in a PEBE → senderPayoff: the ex ante expectation of uˢ(a) over θ ∼ π₀, t ∼ p, nature's outcomes, the sender's randomization and the receiver's mixed action; reason: the payoff used in Appendix C and Appendices D-G; the receiver may mix at ties (no tie-breaking rule is built in)
--   - encoding: A finite → [Fintype A] [Nonempty A]; reason: the receiver has an action; A*(π) is then nonempty and ū, u̲ (real sSup/sInf of a finite set) are the printed max/min
--   - encoding: the sender best-replies "given their belief" at the initial node → senderPayoff E p σs α ≥ senderPayoff E p σs' α for every sender strategy σs'; reason: at the initial node the sender's belief over (θ, t) is π₀ × p (IsInduced.root), so best reply there is ex ante optimality
--   - encoding: every receiver information set h ∈ H → every h with a feasible play (Play.recvInfo p h nonempty); reason: a list of pairs that no feasible play produces is not an information set
--   - reading: "the receiver's payoff is such that a = 0 is optimal when π ∈ [0, 1/4], …" (only the best-reply correspondence is given) → every E : Environment (Fin 2) (Fin 4) with E.Astar π = {a | π 1 ∈ region32 a} on the simplex, ties at the endpoints included; reason: the example depends on uʳ only through A*; Θ = Fin 2 (θ₀ = 0, θ₁ = 1) and A = Fin 4 with us = ![0, 2, 3, 7/2] encode uˢ(a) = a
--   - encoding: "t ∈ {0, 1}, t = 0 with probability 1/3" → p : PMF ℕ with p(0) = 1/3 and p(1) = 2/3; reason: a PMF with these two values vanishes at t ≥ 2
--   - reading: the printed equilibrium (described on the path only) → ∃ σs α ν with IsPEBE, the printed on-path behaviour (uninformative σ₀, type 1's experiment and disclosure after every positive-probability initial outcome) and the printed posteriors; reason: the page specifies play on the path and the receiver's off-path beliefs; the off-path sender behaviour and the receiver's actions are whatever makes the profile an equilibrium
--   - correction: "matching their naive belief at all off-path information sets" (p. 12) → the naive belief is required only at off-path information sets with one disclosed additional outcome; reason: Definition 3 (Appendix A) pins the receiver's belief after a deviation in the initial experiment: the sender chooses $\sigma_0$ before learning $t$ (p. 6), so by condition 3 the nodes that follow a deviating initial pair keep the odds $\pi_0(\theta)\,p(t)\,\sigma_0(s_0\mid\theta)$, and type $0$, who cannot run an additional experiment, always ends at the information set consisting of that pair alone. The receiver's belief there is therefore determined by type 1's continuation play, and with naive beliefs at these sets type 1 has a profitable continuation (fully reveal and disclose only $\theta_1$), so no PEBE with an uninformative initial experiment has naive beliefs at all off-path information sets. At information sets with one disclosed additional outcome the naive belief is what Lemma 2.3 gives ($\max\operatorname{supp}p=1$). The on-path part of the example is unchanged
--
--   **Formalization Note.** This statement supersedes `SelectiveDisclosure.example_section_3_2`, which required the naive belief at every off-path information set and was disproved. It has not been proved.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Example, p. 12 (PDF 13)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_90.hex_be.Def_SelectiveDisclosure_ExampleRegions

namespace SelectiveDisclosure

open Play

/-- **Example (Section 3.2)** (arXiv:2601.05914v1, p. 12, PDF 13). `Θ = {θ₀, θ₁}` (`Fin 2`, a belief
is represented by the probability `π(θ₁)`), `A = {0, 2, 3, 7/2}` (`Fin 4`) with `uˢ(a) = a`, any
receiver payoff whose optimal actions are `0` on `[0, 1/4]`, `2` on `[1/4, 1/2]`, `3` on
`[1/2, 3/4]`, `7/2` on `[3/4, 1]`, prior `π₀(θ₁) = 3/8`, and `t = 0` with probability `1/3`,
`t = 1` with probability `2/3`. Then `V̄(π₀) = 5/2`, and there is a PEBE with sender payoff `5/2` in
which the sender chooses an uninformative initial experiment; type 1 conducts an additional
experiment whose outcome `s` has probability 1 under `θ₁` and `3/5` under `θ₀` and discloses only
`s`; and the receiver's posterior is `1/2` after observing `s`, `1/4` after no additional signal,
and equals the naive belief at all off-path information sets.

**Correction.** The naive-belief clause is required only at off-path information sets with one
disclosed additional outcome (`h.length = 2`). At an off-path information set that consists of a
deviating initial pair alone, the receiver's belief is determined by the continuation play
(Definition 3, condition 3, with type 0 always ending there), and it cannot be naive there when
the initial experiment is uninformative: see the disproof of `SelectiveDisclosure.example_section_3_2`. -/
theorem example_section_3_2_v2 (E : Environment (Fin 2) (Fin 4)) (hus : E.us = ![0, 2, 3, 7 / 2])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region32 a)
    (hprior : E.π0 1 = 3 / 8) (p : PMF ℕ) (hp0 : (p 0).toReal = 1 / 3)
    (hp1 : (p 1).toReal = 2 / 3) :
    E.Vbar = 5 / 2 ∧
    ∃ (σs : SenderStrategy (Fin 2)) (α : ReceiverStrategy (Fin 2) (Fin 4))
      (ν : ConditionalLaw (Play (Fin 2))),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = 5 / 2 ∧
      (∀ σ₀, σs.init σ₀ ≠ 0 → σ₀ 0 = σ₀ 1) ∧
      (∃ (σ : Experiment (Fin 2)) (s : ℕ), (σ 1 s).toReal = 1 ∧ (σ 0 s).toReal = 3 / 5 ∧
        ∀ σ₀ s₀, σs.init σ₀ ≠ 0 → σ₀ 0 s₀ ≠ 0 → σs.next 1 [(σ₀, s₀)] = PMF.pure (some σ) ∧
          σs.disclose 1 [(σ₀, s₀), (σ, s)] = PMF.pure {1} ∧
          ∀ s', s' ≠ s → σ 0 s' ≠ 0 → σs.disclose 1 [(σ₀, s₀), (σ, s')] = PMF.pure ∅) ∧
      (∀ h : Hist (Fin 2), OnPath p σs h → h.length = 2 → recvBelief ν p h 1 = 1 / 2) ∧
      (∀ h : Hist (Fin 2), OnPath p σs h → h.length = 1 → recvBelief ν p h 1 = 1 / 4) ∧
      (∀ h : Hist (Fin 2), (recvInfo p h).Nonempty → ¬ OnPath p σs h → h.length = 2 →
        ∀ θ, recvBelief ν p h θ = naiveBelief E h θ) := by sorry

end SelectiveDisclosure
