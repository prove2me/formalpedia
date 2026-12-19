-- Prove2me | Theorems.hex_4e.hex_4f.Thm_SelectiveDisclosure_example_appendix_f_v2
-- name    : SelectiveDisclosure.example_appendix_f_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T21:07:36.496348+00:00
-- url     : https://prove2.me/theorems/4e4f7301-1e6e-581e-8477-0e3e0952cdb7
-- title:
--   Example (Appendix F) — π₀ = 1/2, p(t) = (1/3)(1/2)^{t−1}: a PEBE attains V̄(π₀) = 5/2 (corrected: t ∈ ℕ; skeptical off-path beliefs only after a disclosed additional outcome)
-- statement:
--   Let $\Theta=\{\theta_0,\theta_1\}$, $A=\{0,2,3\}$, $u^s(a)=a$, $u^r$ any receiver payoff whose optimal actions are $0$ on $[0,1/3]$, $2$ on $[1/3,2/3]$, $3$ on $[2/3,1]$, $\pi_0(\theta_1)=1/2$, and $p(0)=1/3$, $p(t)=\frac13\frac1{2^{t-1}}$ for $t\ge1$. Then $\overline V(\pi_0)=5/2$, the belief $1/3$ is not credible, and there is a PEBE with sender payoff $5/2$ in which (i) the receiver's posterior on $\theta_1$ is $1/3$ at every on-path information set with no additional outcome disclosed and $2/3$ at every on-path information set with one disclosed outcome; (ii) the initial experiment is uninformative; (iii) every type $t\ge1$ conducts $t$ additional experiments, each equal to an experiment $\sigma$ with two outcomes $\underline s,\overline s$, $\sigma(\underline s\mid\theta_0)=2/3$, $\sigma(\overline s\mid\theta_0)=1/3$, $\sigma(\overline s\mid\theta_1)=1$, and discloses only the first realized $\overline s$; (iv) the receiver's posterior on $\theta_1$ is $0$ at every off-path information set with at least one disclosed additional outcome and a non-degenerate naive belief.
--
--   Differences from the source:
--   - reading: a mixed sender strategy is "a distribution of their pure strategies" (p. 6) → SenderStrategy: behavioural strategies, a countably supported distribution (PMF) at each sender information set; reason: the sender has perfect recall (Kuhn); the proofs of Lemma 1 (p. 26) and Theorem 2 (p. 28) pick "any pure strategy that is used by type t with positive probability", which presupposes atoms, and Bayes rule on the path (p. 7) is defined only for countably supported play
--   - encoding: a CPS ν(·|·) on all subsets of the (uncountable) set of terminal nodes, each ν(·|Ω₀) "a probability distribution on Ω₀" (footnote 8; Appendix A, Definition 3) → IsCPS: each conditional ν(·|B), B ⊆ Ω nonempty, is a countably supported distribution (PMF) on the feasible plays, with the chain rule; the receiver's final move is not part of the play; reason: the paper leaves the measure theory open; Lemma 2's proof aggregates node-by-node conditions over an information set, which is valid for countably supported conditionals; the receiver moves last and every result uses only beliefs at the receiver's and the sender's decision nodes
--   - reading: a successor node (x, a, s) for every signal s ∈ S, and every type t ∈ ℕ (Appendix A; footnote 8: "Ω is the set of feasible terminal nodes") → Play.Feasible: a play exists only if p(t) > 0, at most t additional experiments were run, every realized outcome has positive probability in the play's state, and the disclosed indices lie in {1, …, k−1}; reason: Lemma 2.2 needs it: with zero-probability successors, a history whose outcomes are impossible in every state (one in θ₀, another in θ₁) lets condition 3 put any belief on its nodes, so a receiver could believe a state outside supp(π̂_h); Lemma 2.3's proof ("for every x ∈ h, t(x) = n") uses that types outside supp(p) are absent
--   - encoding: "the sender's payoff" in a PEBE → senderPayoff: the ex ante expectation of uˢ(a) over θ ∼ π₀, t ∼ p, nature's outcomes, the sender's randomization and the receiver's mixed action; reason: the payoff used in Appendix C and Appendices D-G; the receiver may mix at ties (no tie-breaking rule is built in)
--   - encoding: A finite → [Fintype A] [Nonempty A]; reason: the receiver has an action; A*(π) is then nonempty and ū, u̲ (real sSup/sInf of a finite set) are the printed max/min
--   - encoding: the sender best-replies "given their belief" at the initial node → senderPayoff E p σs α ≥ senderPayoff E p σs' α for every sender strategy σs'; reason: at the initial node the sender's belief over (θ, t) is π₀ × p (IsInduced.root), so best reply there is ex ante optimality
--   - encoding: every receiver information set h ∈ H → every h with a feasible play (Play.recvInfo p h nonempty); reason: a list of pairs that no feasible play produces is not an information set
--   - correction: "t ∈ {0, 1}" in the setup of Appendix F → types range over ℕ: p(0) = 1/3 and p(t) = (1/3)(1/2)^{t−1} for every t ≥ 1; reason: typo: two sentences later the page gives p(t) = (1/3)(1/2^{t−1}) for all t ∈ ℕ ∖ {0}, which sums to 1 with p(0) = 1/3 only over all t ≥ 1, and (iii) has type t conduct t experiments; with t ∈ {0, 1} the printed p is not a distribution (p(0) + p(1) = 2/3)
--   - reading: "the receiver's optimal action is 0 if π ∈ [0, 1/3], …" → every E : Environment (Fin 2) (Fin 3) with E.Astar π = {a | π 1 ∈ region3 a} on the simplex; reason: the example depends on uʳ only through A*; us = ![0, 2, 3] encodes uˢ(a) = a
--   - reading: the printed equilibrium (i)-(iv) and "Belief 1/3 is not credible" → ∃ σs α ν with IsPEBE and (i)-(iv), reading both posterior values in clause (i) on path; ¬ E.Credible ![2/3, 1/3]; the two outcomes have σ(s̄ | θ₀) = 1/3; reason: the proof introduces the 1/3 and 2/3 calculations as beliefs "on the equilibrium path," while clause (iv) separately assigns posterior 0 at off-path nondegenerate information sets; without the on-path reading, clauses (i) and (iv) conflict at an unused initial experiment; "two signal realizations" with σ(s̲ | θ₀) = 2/3 forces σ(s̄ | θ₀) = 1/3
--   - correction: (iv) "the receiver's posterior belief is 0 at every off-path information set with a non-degenerate naive belief" (p. 29) → only at off-path information sets with at least one disclosed additional outcome; reason: Definition 3 (Appendix A) pins the receiver's belief after a deviation in the initial experiment: the sender chooses $\sigma_0$ before learning $t$ (p. 6), so by condition 3 the nodes that follow a deviating initial pair keep the odds $\pi_0(\theta)\,p(t)\,\sigma_0(s_0\mid\theta)$, and type $0$, who cannot run an additional experiment, always ends at the information set consisting of that pair alone. With $p(0)=\tfrac13$ the receiver's belief at such a set gives positive probability to $\theta_1$ whenever the naive belief does, so (iv) as printed is incompatible with (ii) in every PEBE. After a disclosed additional outcome the skeptical belief is available, because types with further experiments have positive probability. Clauses (i)–(iii) are unchanged
--
--   **Formalization Note.** This statement supersedes `SelectiveDisclosure.example_appendix_f`, which required (iv) at every off-path information set and was disproved. It has not been proved.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Appendix F, pp. 28-30 (PDF 29-31)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_90.hex_be.Def_SelectiveDisclosure_ExampleRegions

namespace SelectiveDisclosure

open Play

/-- **Example (Appendix F)** (arXiv:2601.05914v1, pp. 28-30, PDF 29-31; corrected: types range over
all of `ℕ`). `Θ = {θ₀, θ₁}` (`Fin 2`), `A = {0, 2, 3}` (`Fin 3`) with `uˢ(a) = a`, any receiver
payoff whose optimal actions are `0` on `[0, 1/3]`, `2` on `[1/3, 2/3]`, `3` on `[2/3, 1]`, prior
`π₀(θ₁) = 1/2`, and `p(0) = 1/3`, `p(t) = (1/3)(1/2)^{t−1}` for `t ≥ 1`. Then `V̄(π₀) = 5/2`, the
belief `1/3` is not credible, and there is a PEBE with sender payoff `5/2` in which (i) the
receiver's posterior is `1/3` at every on-path information set with no additional outcome disclosed and
`2/3` at every on-path information set with one additional outcome disclosed, (ii) the sender
conducts an uninformative initial experiment, (iii) a type `t ≥ 1` conducts `t` additional
experiments, each with two outcomes `s̲, s̄`, `σ(s̲ | θ₀) = 2/3`, `σ(s̄ | θ₁) = 1`, and discloses
only the first realized `s̄`, and (iv) the receiver's posterior on `θ₁` is `0` at every off-path
information set with a non-degenerate naive belief.

**Correction.** Clause (iv) is required only at off-path information sets with at least one
disclosed additional outcome (`2 ≤ h.length`). At an off-path information set that consists of a
deviating initial pair alone, type 0 (probability `1/3`) is present in both states with the
naive odds (Definition 3, condition 3), so the receiver's belief on `θ₁` cannot be `0`. -/
theorem example_appendix_f_v2 (E : Environment (Fin 2) (Fin 3)) (hus : E.us = ![0, 2, 3])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region3 a)
    (hprior : E.π0 1 = 1 / 2) (p : PMF ℕ) (hp0 : (p 0).toReal = 1 / 3)
    (hp : ∀ t : ℕ, 1 ≤ t → (p t).toReal = 1 / 3 * (1 / 2) ^ (t - 1)) :
    E.Vbar = 5 / 2 ∧ ¬ E.Credible ![2 / 3, 1 / 3] ∧
    ∃ (σs : SenderStrategy (Fin 2)) (α : ReceiverStrategy (Fin 2) (Fin 3))
      (ν : ConditionalLaw (Play (Fin 2))),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = 5 / 2 ∧
      (∀ h : Hist (Fin 2), OnPath p σs h → h.length = 1 → recvBelief ν p h 1 = 1 / 3) ∧
      (∀ h : Hist (Fin 2), OnPath p σs h → h.length = 2 → recvBelief ν p h 1 = 2 / 3) ∧
      (∀ σ₀, σs.init σ₀ ≠ 0 → σ₀ 0 = σ₀ 1) ∧
      (∃ (σ : Experiment (Fin 2)) (sl sh : ℕ), sl ≠ sh ∧ (σ 0 sl).toReal = 2 / 3 ∧
        (σ 0 sh).toReal = 1 / 3 ∧ (σ 1 sh).toReal = 1 ∧
        ∀ θ t, 1 ≤ t → ∀ hs, σs.fullHistLaw θ t hs ≠ 0 →
          hs.length = t + 1 ∧ (∀ x ∈ hs.tail, x.1 = σ) ∧
          σs.disclose t hs = PMF.pure (firstIdxOf sh hs)) ∧
      (∀ h : Hist (Fin 2), (recvInfo p h).Nonempty → ¬ OnPath p σs h → 2 ≤ h.length →
        0 < naiveBelief E h 0 → 0 < naiveBelief E h 1 → recvBelief ν p h 1 = 0) := by sorry

end SelectiveDisclosure
