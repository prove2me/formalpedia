-- Prove2me | Theorems.hex_be.hex_ad.Thm_ReputationExit_commitment_benefit
-- name    : ReputationExit.commitment_benefit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:49:57.230598+00:00
-- url     : https://prove2.me/theorems/beadc0cd-b562-5257-84c4-1df5336012ba
-- title:
--   Commitment is valuable: $\bar V_0 < V_*$ under Assumptions 1 and 2
-- statement:
--   This is the remark following Assumption 2 in Section 3 of Luo, *Reputation in the Shadow of Exit* (p. 11): "Note that Assumptions 1 and 2 imply that the long-run player benefits from commitment; in particular, for the $\alpha$ that generates $\bar V_0$, we have that
--   $$f(\alpha,0)[v(\alpha,0)+V_*]>f(\alpha,c^*)[v(\alpha,c^*)+V_*]\ge f(\alpha,0)[v(\alpha,0)+\bar V_0]$$
--   first by Assumption 1 and then by Assumption 2. Hence $V_*>\bar V_0$." It is stated here at an arbitrary fixed discount factor $\delta\in(0,1]$, as in Appendix B.3.
--
--   Let $G$ be a stage game satisfying the standing assumptions, with nonempty action sets, and satisfying Assumption 1 (exit-and-payoff monotonicity: $0$ is the unique maximiser of $f(a,c)[v(a,c)+m]$ for every $m\ge0$). Let $c^*$ be a lower Stackelberg action, so that the lower Stackelberg payoff $V_*(\delta)$ is attained at $c^*$. Assume that strict $c^*$ incentive compatibility (Assumption 2) holds: for every $\beta\in[0,1]$ and every short-run best response $\alpha\in N(\beta c^*)$,
--   $$f(\alpha,0)\big[v(\alpha,0)+\delta\,\bar V_0(\delta)\big]<f(\alpha,c^*)\big[v(\alpha,c^*)+\delta\,V_*(\delta)\big].$$
--   Then the upper static payoff is strictly below the lower Stackelberg payoff:
--   $$\bar V_0(\delta)<V_*(\delta).$$
--
--   The gap $V_*>\bar V_0$ is what makes building a reputation for $c^*$ valuable to the long-run player in every later comparison of equilibrium payoffs.
--
--   **Formalization Note.** $f(\alpha,c)[v(\alpha,c)+\delta m]$ is written $\mathrm{pay}(\alpha,c)+\delta\,\mathrm{surv}(\alpha,c)\,m$. The instance `∀ i, Nonempty (A i)` records that action sets are nonempty, which the source assumes implicitly. Without it there are no short-run best responses, so Assumption 2 would hold vacuously.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 3, remark after Assumption 2, p. 11; Appendix B.3, pp. 41-42

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, p. 11: "Assumptions 1 and 2 imply that the long-run player benefits from commitment ... Hence V_* > \bar V_0", at a fixed discount factor (Appendix B.3). -/
theorem commitment_benefit {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    [∀ i, Nonempty (A i)]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C)
    (hcs : G.toEnv.IsLowerStackelbergAction δ cstar) (hIC : G.toEnv.StrictIC δ cstar) :
    G.toEnv.upperStatic δ < G.toEnv.lowerStackelberg δ := by sorry

end ReputationExit
