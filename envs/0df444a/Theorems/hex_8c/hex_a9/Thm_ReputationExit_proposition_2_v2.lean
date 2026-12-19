-- Prove2me | Theorems.hex_8c.hex_a9.Thm_ReputationExit_proposition_2_v2
-- name    : ReputationExit.proposition_2_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:27:27.968407+00:00
-- url     : https://prove2.me/theorems/8ca964fa-5b51-53a5-a316-7bc5d73d881d
-- title:
--   Proposition 2 — complete-information Markov payoffs are repeated static-Nash payoffs
-- statement:
--   Assume the standing assumptions (with every short-run action set $A_i$ non-empty) and Assumption 1, and let $\mu_0(\omega_R)=1$. Then Markov perfect equilibria exist and $[\underline U^M,\bar U^M]=[V_0,\bar V_0]$.
--
--   Differences from the source:
--   - encoding: payoff extrema U, Ubar, U^M, Ubar^M (inf/sup of equilibrium payoffs) → sInf/sSup of the computed equilibrium payoff set, with nonemptiness asserted where a value is claimed; reason: payoffs lie in [0, B(1-xi)/xi] under the standing assumptions, so the extrema are honest once the set is nonempty
--   - reading: public randomization device (p. 8) → not modeled; histories are (y_s, c_s)_{s<t} as printed; reason: Definition 1, footnote 13 and every statement use these histories; the equilibria constructed in the proofs (pp. 27-34) use continuation values attained by pure stationary profiles
--   - reading: consistency: (sigma^n, mu^n) -> (sigma, mu), sigma^n in the strong topology of Luo (2025), supp(P^sigma^n) = H → fully supported trembles of the rational type converging history-wise in action probabilities, with action-record Bayes posteriors converging history-wise to mu; reason: Luo (2025) is not available; on countable C pointwise convergence of masses is total-variation convergence at each history; footnote 9 reads histories as long-run action records, and signal likelihoods cancel in Bayes rule because both types face the same short-run play
--   - generalization: the standing Assumption 2 for c* and connectedness of N(beta c*) (p. 11, p. 7); c* is an arbitrary action, irrelevant at mu_0(omega_R) = 1 → not assumed; reason: the text (p. 12) says the result applies to any repeated game with a dominant long-run action; the Lean claim specializes to the printed one
--   - encoding: each short-run player $i$ chooses $a_i$ from a compact metrizable set $A_i$ (§2.1, p. 7) → every $A_i$ is assumed non-empty; reason: a player with no action is not a player, and with an empty $A_i$ there is no mixed profile and no strategy profile at all, so the Nash correspondence and every equilibrium payoff set are empty while all hypotheses on the primitives hold vacuously
--
--   **Formalization Note.** This statement supersedes `ReputationExit.proposition_2`, which did not require the short-run action sets to be non-empty and was disproved by the degenerate game with one short-run player and $A_0=\emptyset$. Nothing else is changed.
-- source:
--   arXiv:2404.18884v8, Proposition 2, p. 12

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, Proposition 2, p. 12: with `μ₀(ω_R) = 1`,
`[\underline U^M, \bar U^M] = [V_0, \bar V_0]`.

Every short-run action set `Aᵢ` is non-empty (`[∀ i, Nonempty (A i)]`), as in the source, where each short-run
player chooses an action from the compact metrizable set `Aᵢ`. This hypothesis is what distinguishes
this statement from the superseded `ReputationExit.proposition_2`. -/
theorem proposition_2_v2 {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C) :
    (G.toEnv.markovPayoffs cstar 1 1).Nonempty ∧
      Set.Icc (G.toEnv.lowerMarkov cstar 1 1) (G.toEnv.upperMarkov cstar 1 1) =
        Set.Icc (G.toEnv.lowerStatic 1) (G.toEnv.upperStatic 1) := by sorry

end ReputationExit
