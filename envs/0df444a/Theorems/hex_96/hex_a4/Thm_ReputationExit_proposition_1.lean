-- Prove2me | Theorems.hex_96.hex_a4.Thm_ReputationExit_proposition_1
-- name    : ReputationExit.proposition_1
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:31.406894+00:00
-- url     : https://prove2.me/theorems/96a43192-addd-549f-ae6b-66a54cb37c72
-- title:
--   Proposition 1 — complete-information folk payoff interval
-- statement:
--   Assume the standing assumptions and Assumption 1, and let $\mu_0(\omega_R)=1$. If $\bar c$ is an upper Stackelberg action satisfying $\bar c$-IC (for every $\beta\in[0,1]$ and $\alpha\in N(\beta\bar c)$, $f(\alpha,\bar c)[v(\alpha,\bar c)+V^*]>f(\alpha,0)[v(\alpha,0)+\bar V_0]$), then sequential equilibria exist and $[V_0,V^*]\subseteq[\underline U,\bar U]$.
--
--   Differences from the source:
--   - reading: the printed c-bar-IC, not defined in the paper → Definition 2 with (c-bar, V^*) in place of (c*, V_*), for an upper Stackelberg action c-bar; reason: the proof on p. 27 fixes an upper Stackelberg action c-bar and applies "c-bar-incentive compatibility at beta = 1"
--   - encoding: payoff extrema U, Ubar, U^M, Ubar^M (inf/sup of equilibrium payoffs) → sInf/sSup of the computed equilibrium payoff set, with nonemptiness asserted where a value is claimed; reason: payoffs lie in [0, B(1-xi)/xi] under the standing assumptions, so the extrema are honest once the set is nonempty
--   - reading: public randomization device (p. 8) → not modeled; histories are (y_s, c_s)_{s<t} as printed; reason: Definition 1, footnote 13 and every statement use these histories; the equilibria constructed in the proofs (pp. 27-34) use continuation values attained by pure stationary profiles
--   - reading: consistency: (sigma^n, mu^n) -> (sigma, mu), sigma^n in the strong topology of Luo (2025), supp(P^sigma^n) = H → fully supported trembles of the rational type converging history-wise in action probabilities, with action-record Bayes posteriors converging history-wise to mu; reason: Luo (2025) is not available; on countable C pointwise convergence of masses is total-variation convergence at each history; footnote 9 reads histories as long-run action records, and signal likelihoods cancel in Bayes rule because both types face the same short-run play
--   - generalization: the standing Assumption 2 for c* and connectedness of N(beta c*) (p. 11, p. 7); c* is an arbitrary action, irrelevant at mu_0(omega_R) = 1 → not assumed; reason: the result is stated under its own c-bar-IC hypothesis for complete information; the Lean claim specializes to the printed one
-- source:
--   arXiv:2404.18884v8, Proposition 1, p. 12

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, Proposition 1, p. 12: with `μ₀(ω_R) = 1`, if an upper Stackelberg
action `\bar c` satisfies `\bar c`-IC (Definition 2 with `(\bar c, V^*)` in place of `(c*, V_*)`),
then `[V_0, V^*] ⊆ [\underline U, \bar U]`. -/
theorem proposition_1 {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (cbar : G.toEnv.C) (hcbar : G.toEnv.IsUpperStackelbergAction 1 cbar)
    (hic : G.toEnv.StrictICAt 1 cbar (G.toEnv.upperStackelberg 1)) :
    (G.toEnv.seqPayoffs cstar 1 1).Nonempty ∧
      Set.Icc (G.toEnv.lowerStatic 1) (G.toEnv.upperStackelberg 1) ⊆
        Set.Icc (G.toEnv.lowerSeq cstar 1 1) (G.toEnv.upperSeq cstar 1 1) := by sorry

end ReputationExit
