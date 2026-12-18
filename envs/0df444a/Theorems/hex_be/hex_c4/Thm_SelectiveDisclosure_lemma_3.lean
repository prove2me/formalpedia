-- Prove2me | Theorems.hex_be.hex_c4.Thm_SelectiveDisclosure_lemma_3
-- name    : SelectiveDisclosure.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:05.584285+00:00
-- url     : https://prove2.me/theorems/bec47d75-4f36-5edc-a8c3-06feadca4e89
-- title:
--   Lemma 3 — for every ε > 0 a Bayes-plausible σ*_ε induces, near each π ∈ Π*, a belief where a*(π) is the strict best reply, with mass more than 1 − ε on these beliefs
-- statement:
--   Under Assumptions 1-2 with $\sigma^*$ the unique optimal experiment, and for every selection $a^*$ of sender-preferred best responses: for every $\varepsilon>0$ there is $\sigma^*_\varepsilon\in\Sigma[\pi_0]$ and a map $\pi\mapsto\pi_\varepsilon(\pi)$ such that for every $\pi\in\Pi^*$, $\pi_\varepsilon(\pi)\in B(\pi,\varepsilon)$ is induced by $\sigma^*_\varepsilon$ and $A^*(\pi_\varepsilon(\pi))=\{a^*(\pi)\}$, and $\sigma^*_\varepsilon$ assigns probability more than $1-\varepsilon$ to $\Pi^*_\varepsilon=\{\pi_\varepsilon(\pi)\}_{\pi\in\Pi^*}$.
--
--   Differences from the source:
--   - encoding: σ*, the unique optimal experiment (Assumption 2) → a variable σstar : ProbabilityMeasure (Belief Θ) with hA2 : E.IsUniqueOptimal σstar; reason: names the object; IsUniqueOptimal is Assumption 2 together with σ* = the optimum
--   - reading: Σ[π] ⊆ Δ(Δ(Θ)), the distributions over beliefs with mean π; V̄(π₀) = max over Σ[π₀] (equation (1)) → BayesPlausible: Borel probability measures on the simplex with barycenter π₀; Vbar: the real sSup of E_σ ū over them; reason: Lemma 4's proof (p. 25) uses Portmanteau and compactness of Σ[π₀], so Σ[π₀] contains all Borel measures; the sup is attained (Carathéodory), so sSup is the printed max
--   - encoding: A finite → [Fintype A] [Nonempty A]; reason: the receiver has an action; A*(π) is then nonempty and ū, u̲ (real sSup/sInf of a finite set) are the printed max/min
--   - generalization: a*(π), "the sender-preferred receiver best response" (one fixed selection) → every selection astar with E.IsSenderPreferred π (astar π) for all π; reason: the conclusion holds for each selection, in particular for the paper's
--   - reading: B(π, ε), "the set of beliefs that has distance less than ε to π" (no norm named) → Metric.ball for the sup-norm distance on Δ(Θ) ⊆ ℝ^Θ; reason: all norms on ℝ^Θ are equivalent; the proof works for any of them
--   - encoding: "an experiment σ*_ε" → σε : ProbabilityMeasure (Belief Θ) with E.BayesPlausible σε; reason: an experiment is identified with its Bayes-plausible distribution of beliefs (p. 8); the proof constructs σ*_ε ∈ Σ[π₀]
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Lemma 3, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

open MeasureTheory

namespace SelectiveDisclosure

/-- **Lemma 3** (arXiv:2601.05914v1, Lemma 3, p. 22, PDF 23). Let `σ*` be the unique optimal
experiment and `a*` a sender-preferred receiver best response. For every `ε > 0` there is a
Bayes-plausible experiment `σ*_ε` such that for every `π ∈ Π*` some belief `π_ε(π) ∈ B(π, ε)`
induced by `σ*_ε` has `a*(π)` as the receiver's unique best reply, and `σ*_ε` assigns probability
more than `1 − ε` to `Π*_ε = {π_ε(π)}_{π ∈ Π*}`. -/
theorem lemma_3 {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (astar : Belief Θ → A) (hastar : ∀ π : Belief Θ, E.IsSenderPreferred (π : Θ → ℝ) (astar π))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ σε : ProbabilityMeasure (Belief Θ), E.BayesPlausible σε ∧
      ∃ πε : Belief Θ → Belief Θ,
        (∀ π : Belief Θ, Induces σstar π →
          dist (πε π) π < ε ∧ Induces σε (πε π) ∧ E.Astar (πε π : Θ → ℝ) = {astar π}) ∧
        1 - ε < ((σε : Measure (Belief Θ)) (πε '' {π | Induces σstar π})).toReal := by sorry

end SelectiveDisclosure
