-- Prove2me | Theorems.hex_65.hex_e1.Thm_ReputationExit_regime_ic_iff_premium
-- name    : ReputationExit.regime_ic_iff_premium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:27.174393+00:00
-- url     : https://prove2.me/theorems/65e1b801-02ac-5475-92f9-d2f8ab762575
-- title:
--   Regime game: $c^*$-incentive compatibility $\iff V^*-\bar V^0>\kappa(c^*)$ $\iff \kappa(c^*)(1-S_0)<S_1-S_0$
-- statement:
--   Incentive compatibility in the regime-change game reduces to a comparison between the reputation premium and the cost of the commitment posture (Luo, *Reputation in the Shadow of Exit*, Section 5.2, p. 21, and proof of Theorem 2, p. 36).
--
--   **Setting.** Fix the regime-change game of Section 5 with noise scale $\varsigma>0$ satisfying Assumption 3, and suppose $\kappa(0)=0$. Let the regime's action set be any $C\ni0$, and let $c\in C$. In this game:
--
--   - the dissidents' attack profile $\pi$ determines the survival probability $S(\pi)$, which does not depend on the regime's action;
--   - the regime's stage payoff is $S(\pi)(1-\kappa(c))$.
--
--   Write $\bar V^0$ for the upper static Nash value at discount factor $1$. Recall that $c$ is strictly (resp. weakly) incentive compatible with continuation value $V$ if, for every $\beta\in[0,1]$ and every equilibrium attack profile $\pi$ against the mixture $\beta c+(1-\beta)0$,
--
--   $$
--   S(\pi)\big[1+\bar V^0\big]\ <\ (\le)\ S(\pi)\big[1-\kappa(c)+V\big].
--   $$
--
--   Assume that at least one such equilibrium profile exists for some $\beta\in[0,1]$.
--
--   **Statement.**
--
--   1. $c$ is strictly incentive compatible with continuation value $V$ if and only if $\kappa(c)<V-\bar V^0$.
--   2. $c$ is weakly incentive compatible with continuation value $V$ if and only if $\kappa(c)\le V-\bar V^0$.
--   3. **Survival form.** For survival probabilities $S_0,S_1<1$, with $V^*=\frac{S_1(1-\kappa(c))}{1-S_1}$ and $V^0=\frac{S_0}{1-S_0}$,
--   $$
--   \kappa(c)<V^*-V^0\iff \kappa(c)\,(1-S_0)<S_1-S_0 .
--   $$
--
--   Taking $V=V^*$ in part 1 gives the p. 21 reformulation: $c^*$-incentive compatibility is equivalent to $V^*-V^0>\kappa(c^*)$. Part 3 is the "some algebra" step on p. 36, which converts this into a comparison of survival probabilities. The proof of Theorem 2 then bounds those probabilities with Chebyshev's inequality.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 21 (c*-IC equivalent to V* - V0 > κ(c*)); Appendix, proof of Theorem 2, p. 36 (IC equivalent to P(c*) - P(0) ≥ κ(c*)[1 - P(0)]); Definition 2 (incentive compatibility)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- Luo, arXiv:2404.18884v8, Section 5.2, p. 21 ("c*-incentive compatibility is equivalent to the inequality V* - V⁰ > κ(c*)") and proof of Theorem 2, p. 36 ("incentive compatibility is equivalent to P(c*) - P(0) ≥ κ(c*)[1 - P(0)]"): in the ς-regime game under Assumption 3 with κ(0) = 0, strict (weak) IC of c with continuation value V holds iff κ(c) < (≤) V - V̄⁰; and with V* = S₁(1-κ)/(1-S₁), V⁰ = S₀/(1-S₀) the premium inequality is equivalent to κ(1-S₀) < S₁ - S₀. -/
theorem regime_ic_iff_premium (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς) (hκ0 : G.kappa 0 = 0)
    (C : Set ℝ) (h0 : (0 : ℝ) ∈ C) (c : (G.toEnv ς C h0).C) (V : ℝ)
    (hne : ∃ β ∈ Set.Icc (0 : ℝ) 1,
      ((G.toEnv ς C h0).resp ((G.toEnv ς C h0).binary β c)).Nonempty) :
    ((G.toEnv ς C h0).StrictICAt 1 c V ↔ G.kappa c < V - (G.toEnv ς C h0).upperStatic 1) ∧
    ((G.toEnv ς C h0).WeakICAt 1 c V ↔ G.kappa c ≤ V - (G.toEnv ς C h0).upperStatic 1) ∧
    (∀ S0 S1 : ℝ, S0 < 1 → S1 < 1 →
      (G.kappa c < S1 * (1 - G.kappa c) / (1 - S1) - S0 / (1 - S0) ↔
        G.kappa c * (1 - S0) < S1 - S0)) := by sorry

end ReputationExit
