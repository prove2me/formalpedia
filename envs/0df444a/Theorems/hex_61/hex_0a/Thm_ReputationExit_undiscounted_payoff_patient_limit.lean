-- Prove2me | Theorems.hex_61.hex_0a.Thm_ReputationExit_undiscounted_payoff_patient_limit
-- name    : ReputationExit.undiscounted_payoff_patient_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:08:30.417363+00:00
-- url     : https://prove2.me/theorems/610a1f10-a955-505d-b989-73ccaccec5da
-- title:
--   Undiscounted payoffs with exit are the patient limit of discounted payoffs
-- statement:
--   This formalizes the remark on p. 9 of Luo, *Reputation in the Shadow of Exit* (Section 2), made right after the long-run player's payoff is defined: "Note payoffs here are not discounted. Appendix B studies the discounted repeated game and shows the game here is the standard limit as players become patient, but with exit."
--
--   Let $f_s$ be the per-period survival probabilities and $v_t$ the stage payoffs along a sequence of play $\{a_t,c_t\}$. The undiscounted payoff of p. 9 is
--   $$V(\{a_t,c_t\})=\sum_{t=0}^{\infty}v_t\prod_{s=0}^{t}f_s,$$
--   and the payoff in the discounted game with discount factor $\delta$ is $\sum_{t\ge0}\delta^t v_t\prod_{s\le t}f_s$. Suppose the undiscounted series converges to $V$, i.e. its partial sums tend to $V$. Then the discounted payoffs converge to the undiscounted payoff as the long-run player becomes patient:
--   $$\lim_{\delta\to1^-}\ \sum_{t=0}^{\infty}\delta^t\,v_t\prod_{s=0}^{t}f_s\;=\;\sum_{t=0}^{\infty}v_t\prod_{s=0}^{t}f_s .$$
--
--   This is the sense in which the main text's undiscounted game with exit is the patient limit of the discounted game of Appendix B. It is why the discount factor can be omitted in the main exposition, which refers to this case as "extreme patience". The payoff is not normalized by $(1-\delta)$; by contrast, Lemma B.1 shows that normalized payoffs vanish in this limit.
--
--   **Formalization Note** Only convergence of the partial sums is assumed, so conditionally convergent payoff streams are included. No sign or range condition on $f_s$ or $v_t$ is needed.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 2 (Model), p. 9, paragraph after the payoff definition; Supplemental Appendix B, p. 38

import Mathlib.Analysis.Complex.AbelLimit
set_option autoImplicit false

namespace ReputationExit

open Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 2, p. 9: the undiscounted payoff with exit "is the standard limit as players become patient" of the discounted payoffs (Appendix B). -/
theorem undiscounted_payoff_patient_limit (f v : ℕ → ℝ) (V : ℝ)
    (hconv : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n, v t * ∏ s ∈ Finset.range (t + 1), f s)
      atTop (𝓝 V)) :
    Tendsto (fun δ : ℝ => ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (𝓝[<] 1) (𝓝 V) := by sorry

end ReputationExit
