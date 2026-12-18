-- Prove2me | Theorems.hex_4d.hex_52.Thm_ReputationExit_lemma_3
-- name    : ReputationExit.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:43.826392+00:00
-- url     : https://prove2.me/theorems/4d52e43f-931b-5b00-94e6-55d6cdef027a
-- title:
--   Lemma 3 — the long-run player never mixes in Markov-perfect equilibrium
-- statement:
--   Assume the standing assumptions (including connectedness of $N(\beta c^*)$), Assumptions 1 and 2 for a lower Stackelberg action $c^*$, and $\mu_0(\omega_R)=p\in(0,1]$. In every Markov perfect equilibrium, at every history the rational long-run player's stage strategy has a one-point support.
--
--   Differences from the source:
--   - reading: a full-support prior (p. 9); mu_0(omega_R) = 1 in Section 3.1 → p in (0,1]; reason: as for Lemma 1
--   - reading: consistency: (sigma^n, mu^n) -> (sigma, mu), sigma^n in the strong topology of Luo (2025), supp(P^sigma^n) = H → fully supported trembles of the rational type converging history-wise in action probabilities, with action-record Bayes posteriors converging history-wise to mu; reason: Luo (2025) is not available; on countable C pointwise convergence of masses is total-variation convergence at each history; footnote 9 reads histories as long-run action records, and signal likelihoods cancel in Bayes rule because both types face the same short-run play
--   - reading: public randomization device (p. 8) → not modeled; histories are (y_s, c_s)_{s<t} as printed; reason: Definition 1, footnote 13 and every statement use these histories; the equilibria constructed in the proofs (pp. 27-34) use continuation values attained by pure stationary profiles
-- source:
--   arXiv:2404.18884v8, Lemma 3, p. 17

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, Lemma 3, p. 17: under Assumptions 1 and 2, in a Markov perfect
equilibrium the rational type's stage strategy has a one-point support at every history. -/
theorem lemma_3 {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar) (hconn : G.ConnectedNash cstar)
    (hA2 : G.toEnv.StrictIC 1 cstar)
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hσ : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) :
    ∀ h : G.toEnv.History, ∃ c, (σ.long h).support = {c} := by sorry

end ReputationExit
