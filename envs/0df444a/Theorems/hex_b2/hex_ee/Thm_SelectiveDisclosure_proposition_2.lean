-- Prove2me | Theorems.hex_b2.hex_ee.Thm_SelectiveDisclosure_proposition_2
-- name    : SelectiveDisclosure.proposition_2
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:24.070566+00:00
-- url     : https://prove2.me/theorems/b2eef27b-b536-5a45-97ca-43a064808fb8
-- title:
--   Proposition 2 — if infinitely many types have positive probability, some PEBE fully reveals θ initially and runs no additional experiment on the path
-- statement:
--   Under Assumptions 1-2, if $p\in\Delta(\mathbb N)$ assigns positive probability to infinitely many types, there is a PEBE in which the sender fully reveals $\theta$ (every initial experiment the sender uses is fully revealing) and conducts no additional experiments on the equilibrium path (every positive-probability full history of every positive-probability type consists of the initial pair alone).
--
--   Differences from the source:
--   - reading: a mixed sender strategy is "a distribution of their pure strategies" (p. 6) → SenderStrategy: behavioural strategies, a countably supported distribution (PMF) at each sender information set; reason: the sender has perfect recall (Kuhn); the proofs of Lemma 1 (p. 26) and Theorem 2 (p. 28) pick "any pure strategy that is used by type t with positive probability", which presupposes atoms, and Bayes rule on the path (p. 7) is defined only for countably supported play
--   - encoding: a CPS ν(·|·) on all subsets of the (uncountable) set of terminal nodes, each ν(·|Ω₀) "a probability distribution on Ω₀" (footnote 8; Appendix A, Definition 3) → IsCPS: each conditional ν(·|B), B ⊆ Ω nonempty, is a countably supported distribution (PMF) on the feasible plays, with the chain rule; the receiver's final move is not part of the play; reason: the paper leaves the measure theory open; Lemma 2's proof aggregates node-by-node conditions over an information set, which is valid for countably supported conditionals; the receiver moves last and every result uses only beliefs at the receiver's and the sender's decision nodes
--   - reading: a successor node (x, a, s) for every signal s ∈ S, and every type t ∈ ℕ (Appendix A; footnote 8: "Ω is the set of feasible terminal nodes") → Play.Feasible: a play exists only if p(t) > 0, at most t additional experiments were run, every realized outcome has positive probability in the play's state, and the disclosed indices lie in {1, …, k−1}; reason: Lemma 2.2 needs it: with zero-probability successors, a history whose outcomes are impossible in every state (one in θ₀, another in θ₁) lets condition 3 put any belief on its nodes, so a receiver could believe a state outside supp(π̂_h); Lemma 2.3's proof ("for every x ∈ h, t(x) = n") uses that types outside supp(p) are absent
--   - encoding: "the sender's payoff" in a PEBE → senderPayoff: the ex ante expectation of uˢ(a) over θ ∼ π₀, t ∼ p, nature's outcomes, the sender's randomization and the receiver's mixed action; reason: the payoff used in Appendix C and Appendices D-G; the receiver may mix at ties (no tie-breaking rule is built in)
--   - encoding: A finite → [Fintype A] [Nonempty A]; reason: the receiver has an action; A*(π) is then nonempty and ū, u̲ (real sSup/sInf of a finite set) are the printed max/min
--   - encoding: the sender best-replies "given their belief" at the initial node → senderPayoff E p σs α ≥ senderPayoff E p σs' α for every sender strategy σs'; reason: at the initial node the sender's belief over (θ, t) is π₀ × p (IsInduced.root), so best reply there is ex ante optimality
--   - encoding: "the sender fully reveals θ" → every σ₀ with σs.init σ₀ ≠ 0 is FullyRevealing (no outcome has positive probability in two states); reason: the initial outcome then identifies θ
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Proposition 2, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

namespace SelectiveDisclosure

/-- **Proposition 2** (arXiv:2601.05914v1, Proposition 2, p. 16, PDF 17). If `p ∈ Δ(ℕ)` assigns
positive probability to infinitely many types, there is a PEBE in which the sender fully reveals
`θ` (every initial experiment used is fully revealing) and conducts no additional experiments on
the equilibrium path. -/
theorem proposition_2 {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1) (hA2 : E.Assumption2)
    (p : PMF ℕ) (hp : {t | p t ≠ 0}.Infinite) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧
      (∀ σ₀, σs.init σ₀ ≠ 0 → FullyRevealing σ₀) ∧
      (∀ θ t, p t ≠ 0 → ∀ hs, σs.fullHistLaw θ t hs ≠ 0 → hs.length = 1) := by sorry

end SelectiveDisclosure
