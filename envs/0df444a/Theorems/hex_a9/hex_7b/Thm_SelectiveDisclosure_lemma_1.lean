-- Prove2me | Theorems.hex_a9.hex_7b.Thm_SelectiveDisclosure_lemma_1
-- name    : SelectiveDisclosure.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:12.602529+00:00
-- url     : https://prove2.me/theorems/a97b7de1-a442-5ae5-9a73-104777d955cd
-- title:
--   Lemma 1 — if σ* induces a non-credible belief, every PEBE pays at most V̄(π₀) − η on an open set of type distributions containing Unif{0, …, n}
-- statement:
--   Under Assumptions 1-2 with $\sigma^*$ the unique optimal experiment (no monotonicity): if $\sigma^*$ induces a non-credible belief, there exist $\eta>0$, $n\in\mathbb N$ and a set $U$ of type distributions, open in the product topology and containing the uniform distribution on $\{0,1,\dots,n\}$, such that for every $p\in U$ the sender's payoff in every PEBE is at most $\overline V(\pi_0)-\eta$.
--
--   Differences from the source:
--   - reading: a mixed sender strategy is "a distribution of their pure strategies" (p. 6) → SenderStrategy: behavioural strategies, a countably supported distribution (PMF) at each sender information set; reason: the sender has perfect recall (Kuhn); the proofs of Lemma 1 (p. 26) and Theorem 2 (p. 28) pick "any pure strategy that is used by type t with positive probability", which presupposes atoms, and Bayes rule on the path (p. 7) is defined only for countably supported play
--   - encoding: a CPS ν(·|·) on all subsets of the (uncountable) set of terminal nodes, each ν(·|Ω₀) "a probability distribution on Ω₀" (footnote 8; Appendix A, Definition 3) → IsCPS: each conditional ν(·|B), B ⊆ Ω nonempty, is a countably supported distribution (PMF) on the feasible plays, with the chain rule; the receiver's final move is not part of the play; reason: the paper leaves the measure theory open; Lemma 2's proof aggregates node-by-node conditions over an information set, which is valid for countably supported conditionals; the receiver moves last and every result uses only beliefs at the receiver's and the sender's decision nodes
--   - reading: a successor node (x, a, s) for every signal s ∈ S, and every type t ∈ ℕ (Appendix A; footnote 8: "Ω is the set of feasible terminal nodes") → Play.Feasible: a play exists only if p(t) > 0, at most t additional experiments were run, every realized outcome has positive probability in the play's state, and the disclosed indices lie in {1, …, k−1}; reason: Lemma 2.2 needs it: with zero-probability successors, a history whose outcomes are impossible in every state (one in θ₀, another in θ₁) lets condition 3 put any belief on its nodes, so a receiver could believe a state outside supp(π̂_h); Lemma 2.3's proof ("for every x ∈ h, t(x) = n") uses that types outside supp(p) are absent
--   - encoding: "the sender's payoff" in a PEBE → senderPayoff: the ex ante expectation of uˢ(a) over θ ∼ π₀, t ∼ p, nature's outcomes, the sender's randomization and the receiver's mixed action; reason: the payoff used in Appendix C and Appendices D-G; the receiver may mix at ties (no tie-breaking rule is built in)
--   - encoding: A finite → [Fintype A] [Nonempty A]; reason: the receiver has an action; A*(π) is then nonempty and ū, u̲ (real sSup/sInf of a finite set) are the printed max/min
--   - encoding: the sender best-replies "given their belief" at the initial node → senderPayoff E p σs α ≥ senderPayoff E p σs' α for every sender strategy σs'; reason: at the initial node the sender's belief over (θ, t) is π₀ × p (IsInduced.root), so best reply there is ex ante optimality
--   - encoding: σ*, the unique optimal experiment (Assumption 2) → a variable σstar : ProbabilityMeasure (Belief Θ) with hA2 : E.IsUniqueOptimal σstar; reason: names the object; IsUniqueOptimal is Assumption 2 together with σ* = the optimum
--   - reading: Σ[π] ⊆ Δ(Δ(Θ)), the distributions over beliefs with mean π; V̄(π₀) = max over Σ[π₀] (equation (1)) → BayesPlausible: Borel probability measures on the simplex with barycenter π₀; Vbar: the real sSup of E_σ ū over them; reason: Lemma 4's proof (p. 25) uses Portmanteau and compactness of Σ[π₀], so Σ[π₀] contains all Borel measures; the sup is attained (Carathéodory), so sSup is the printed max
--   - encoding: u(θ), the sender's payoff from the receiver's unique best reply in state θ → uState θ = ū(δ_θ); reason: under Assumption 1 (a hypothesis) the best reply at δ_θ is unique, so ū(δ_θ) is its payoff
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Lemma 1, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_84.hex_84.Def_SelectiveDisclosure_IsProductOpen

open MeasureTheory

namespace SelectiveDisclosure

/-- **Lemma 1** (arXiv:2601.05914v1, Lemma 1, p. 10, PDF 11). If the unique optimal experiment
`σ*` induces a non-credible belief, then there exist `η > 0`, `n ∈ ℕ` and an open set of type
distributions (product topology) containing the uniform distribution on `{0, 1, …, n}` such that
for every `p` in this set the sender's payoff in any PEBE is at most `V̄(π₀) − η`. -/
theorem lemma_1 {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (hnc : ∃ π : Belief Θ, Induces σstar π ∧ ¬ E.Credible (π : Θ → ℝ)) :
    ∃ η > 0, ∃ n : ℕ, ∃ U : Set (PMF ℕ), IsProductOpen U ∧ uniformUpTo n ∈ U ∧
      ∀ p ∈ U, ∀ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
        (ν : ConditionalLaw (Play Θ)), IsPEBE E p σs α ν →
        senderPayoff E p σs α ≤ E.Vbar - η := by sorry

end SelectiveDisclosure
