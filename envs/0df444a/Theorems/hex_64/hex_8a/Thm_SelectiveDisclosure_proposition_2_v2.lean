-- Prove2me | Theorems.hex_64.hex_8a.Thm_SelectiveDisclosure_proposition_2_v2
-- name    : SelectiveDisclosure.proposition_2_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T21:07:25.413649+00:00
-- url     : https://prove2.me/theorems/648ae6bc-07ae-57ea-96fb-8946f93124e5
-- title:
--   Proposition 2 — if infinitely many types have positive probability, some PEBE fully reveals θ initially and runs no additional experiment on the path (corrected: p(0) = 0)
-- statement:
--   Under Assumptions 1-2, if $p\in\Delta(\mathbb N)$ assigns positive probability to infinitely many types and probability $0$ to type $0$, there is a PEBE in which the sender fully reveals $\theta$ (every initial experiment the sender uses is fully revealing) and conducts no additional experiments on the equilibrium path (every positive-probability full history of every positive-probability type consists of the initial pair alone).
--
--   Differences from the source:
--   - reading: a mixed sender strategy is "a distribution of their pure strategies" (p. 6) → SenderStrategy: behavioural strategies, a countably supported distribution (PMF) at each sender information set; reason: the sender has perfect recall (Kuhn); the proofs of Lemma 1 (p. 26) and Theorem 2 (p. 28) pick "any pure strategy that is used by type t with positive probability", which presupposes atoms, and Bayes rule on the path (p. 7) is defined only for countably supported play
--   - encoding: a CPS ν(·|·) on all subsets of the (uncountable) set of terminal nodes, each ν(·|Ω₀) "a probability distribution on Ω₀" (footnote 8; Appendix A, Definition 3) → IsCPS: each conditional ν(·|B), B ⊆ Ω nonempty, is a countably supported distribution (PMF) on the feasible plays, with the chain rule; the receiver's final move is not part of the play; reason: the paper leaves the measure theory open; Lemma 2's proof aggregates node-by-node conditions over an information set, which is valid for countably supported conditionals; the receiver moves last and every result uses only beliefs at the receiver's and the sender's decision nodes
--   - reading: a successor node (x, a, s) for every signal s ∈ S, and every type t ∈ ℕ (Appendix A; footnote 8: "Ω is the set of feasible terminal nodes") → Play.Feasible: a play exists only if p(t) > 0, at most t additional experiments were run, every realized outcome has positive probability in the play's state, and the disclosed indices lie in {1, …, k−1}; reason: Lemma 2.2 needs it: with zero-probability successors, a history whose outcomes are impossible in every state (one in θ₀, another in θ₁) lets condition 3 put any belief on its nodes, so a receiver could believe a state outside supp(π̂_h); Lemma 2.3's proof ("for every x ∈ h, t(x) = n") uses that types outside supp(p) are absent
--   - encoding: "the sender's payoff" in a PEBE → senderPayoff: the ex ante expectation of uˢ(a) over θ ∼ π₀, t ∼ p, nature's outcomes, the sender's randomization and the receiver's mixed action; reason: the payoff used in Appendix C and Appendices D-G; the receiver may mix at ties (no tie-breaking rule is built in)
--   - encoding: A finite → [Fintype A] [Nonempty A]; reason: the receiver has an action; A*(π) is then nonempty and ū, u̲ (real sSup/sInf of a finite set) are the printed max/min
--   - encoding: the sender best-replies "given their belief" at the initial node → senderPayoff E p σs α ≥ senderPayoff E p σs' α for every sender strategy σs'; reason: at the initial node the sender's belief over (θ, t) is π₀ × p (IsInduced.root), so best reply there is ex ante optimality
--   - encoding: "the sender fully reveals θ" → every σ₀ with σs.init σ₀ ≠ 0 is FullyRevealing (no outcome has positive probability in two states); reason: the initial outcome then identifies θ
--   - correction: every $p$ with infinitely many types of positive probability → moreover $p(0)=0$; reason: the proof (p. 17) gives the receiver, at every off-path information set, the belief concentrated on the worst state in the support of the naive belief. Definition 3 (Appendix A) pins the receiver's belief after a deviation in the initial experiment: the sender chooses $\sigma_0$ before learning $t$ (p. 6), so by condition 3 the nodes that follow a deviating initial pair keep the odds $\pi_0(\theta)\,p(t)\,\sigma_0(s_0\mid\theta)$, and type $0$, who cannot run an additional experiment, always ends at the information set consisting of that pair alone, so the belief there keeps weight at least $p(0)$ times the naive odds on every state and is not skeptical. With $A=\{0,2,3\}$, best-reply regions $[0,\tfrac13],[\tfrac13,\tfrac23],[\tfrac23,1]$, a uniform prior and $p(0)=\tfrac23$, a deviation to an uninformative initial experiment leads to a belief in $[\tfrac25,\tfrac35]$ and payoff $2>\tfrac32$, so no PEBE is fully revealing. With $p(0)=0$ every type can run the fully revealing additional experiment of the construction. Excluded: type distributions with $p(0)>0$
--
--   **Formalization Note.** This statement supersedes `SelectiveDisclosure.proposition_2`, which allowed $p(0)>0$ and was disproved. It has not been proved.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Proposition 2, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

namespace SelectiveDisclosure

/-- **Proposition 2** (arXiv:2601.05914v1, Proposition 2, p. 16, PDF 17). If `p ∈ Δ(ℕ)` assigns
positive probability to infinitely many types, there is a PEBE in which the sender fully reveals
`θ` (every initial experiment used is fully revealing) and conducts no additional experiments on
the equilibrium path.

**Correction (`hp0`).** Type `0` has probability zero. The construction in the proof (p. 17) gives
the receiver the skeptical belief at every off-path information set; after a deviation in the
initial experiment this contradicts Definition 3 when `p 0 > 0`, because type 0 cannot run an
additional experiment and always ends at the information set consisting of the deviating pair. -/
theorem proposition_2_v2 {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1) (hA2 : E.Assumption2)
    (p : PMF ℕ) (hp : {t | p t ≠ 0}.Infinite) (hp0 : p 0 = 0) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧
      (∀ σ₀, σs.init σ₀ ≠ 0 → FullyRevealing σ₀) ∧
      (∀ θ t, p t ≠ 0 → ∀ hs, σs.fullHistLaw θ t hs ≠ 0 → hs.length = 1) := by sorry

end SelectiveDisclosure
