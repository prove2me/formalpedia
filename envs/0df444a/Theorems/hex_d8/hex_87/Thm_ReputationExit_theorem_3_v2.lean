-- Prove2me | Theorems.hex_d8.hex_87.Thm_ReputationExit_theorem_3_v2
-- name    : ReputationExit.theorem_3_v2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:29:17.268667+00:00
-- url     : https://prove2.me/theorems/d8876d29-b623-5664-b823-ac961018a8be
-- title:
--   Theorem 3 — discounted Markov commitment and converse
-- statement:
--   Assume the standing assumptions (with every short-run action set $A_i$ non-empty) and Assumption 1, and let $c^*(\delta)$ be a selection of lower Stackelberg actions of the $\delta$-discounted game with $N(\beta c^*(\delta))$ connected, types $\Omega(\delta)=\{\omega_R,\omega_{c^*(\delta)}\}$. If asymptotic strict $c^*$ incentive compatibility holds, then for every prior $\mu_0(\omega_R)\in(0,1)$, Markov perfect equilibria exist for $\delta$ near $1$ and $\limsup_{\delta\to1}|\underline U^M(\delta)-V_*(\delta)|=0$. Conversely, if the primitives are monotone, $N(0)$ is single-valued and asymptotic weak $c^*$ incentive compatibility fails, then $\limsup_{(\delta,\mu_0(\omega_R))\to(1,1)}|\underline U^M(\delta)-V_*(\delta)|>0$.
--
--   Differences from the source:
--   - encoding: limsup_{delta->1} |U^M(delta) - V_*(delta)| = 0 → eventual existence of MPE and Tendsto |U^M(delta) - V_*(delta)| -> 0 as delta -> 1-; reason: equivalent for nonnegative quantities and free of the real limsup default
--   - encoding: the joint limsup > 0 → exists eps > 0, frequently in (delta, p) -> (1-, 1-): no MPE or gap >= eps; reason: as in Theorem 1
--   - reading: c* "a single selection" from c*(delta) (p. 41) → any selection cs with cs(delta) a lower Stackelberg action for every delta in (0,1); reason: the theorem is stated for the selected commitment types
--   - encoding: payoff extrema U, Ubar, U^M, Ubar^M (inf/sup of equilibrium payoffs) → sInf/sSup of the computed equilibrium payoff set, with nonemptiness asserted where a value is claimed; reason: payoffs lie in [0, B(1-xi)/xi] under the standing assumptions, so the extrema are honest once the set is nonempty
--   - reading: public randomization device (p. 8) → not modeled; histories are (y_s, c_s)_{s<t} as printed; reason: Definition 1, footnote 13 and every statement use these histories; the equilibria constructed in the proofs (pp. 27-34) use continuation values attained by pure stationary profiles
--   - reading: consistency: (sigma^n, mu^n) -> (sigma, mu), sigma^n in the strong topology of Luo (2025), supp(P^sigma^n) = H → fully supported trembles of the rational type converging history-wise in action probabilities, with action-record Bayes posteriors converging history-wise to mu; reason: Luo (2025) is not available; on countable C pointwise convergence of masses is total-variation convergence at each history; footnote 9 reads histories as long-run action records, and signal likelihoods cancel in Bayes rule because both types face the same short-run play
--   - encoding: each short-run player $i$ chooses $a_i$ from a compact metrizable set $A_i$ (§2.1, p. 7) → every $A_i$ is assumed non-empty; reason: a player with no action is not a player, and with an empty $A_i$ there is no mixed profile and no strategy profile at all, so the Nash correspondence and every equilibrium payoff set are empty while all hypotheses on the primitives hold vacuously
--
--   **Formalization Note.** This statement supersedes `ReputationExit.theorem_3`, which did not require the short-run action sets to be non-empty and was disproved by the degenerate game with one short-run player and $A_0=\emptyset$. Nothing else is changed.
-- source:
--   arXiv:2404.18884v8, Theorem 3, p. 42

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted

set_option autoImplicit false

namespace ReputationExit

open Filter Set Topology

/-- Luo, arXiv:2404.18884v8, Theorem 3, p. 42: the discounted game with types
`Ω(δ) = {ω_R, ω_{c*(δ)}}` for a selection `cs δ ∈ c*(δ)`.

Every short-run action set `Aᵢ` is non-empty (`[∀ i, Nonempty (A i)]`), as in the source, where each short-run
player chooses an action from the compact metrizable set `Aᵢ`. This hypothesis is what distinguishes
this statement from the superseded `ReputationExit.theorem_3`. -/
theorem theorem_3_v2 {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cs : ℝ → G.toEnv.C)
    (hcs : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.toEnv.IsLowerStackelbergAction δ (cs δ))
    (hconn : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.ConnectedNash (cs δ)) :
    (G.toEnv.AsymptoticStrictIC cs → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (∀ᶠ δ in 𝓝[<] (1 : ℝ), (G.toEnv.markovPayoffs (cs δ) δ p).Nonempty) ∧
      Tendsto (fun δ => |G.toEnv.lowerMarkov (cs δ) δ p - G.toEnv.lowerStackelberg δ|)
        (𝓝[<] (1 : ℝ)) (𝓝 0)) ∧
    (G.Monotone → G.NashZeroSingleValued → ¬ G.toEnv.AsymptoticWeakIC cs →
      ∃ ε > 0, ∃ᶠ q in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
        G.toEnv.markovPayoffs (cs q.1) q.1 q.2 = ∅ ∨
          ε ≤ |G.toEnv.lowerMarkov (cs q.1) q.1 q.2 - G.toEnv.lowerStackelberg q.1|) := by sorry

end ReputationExit
