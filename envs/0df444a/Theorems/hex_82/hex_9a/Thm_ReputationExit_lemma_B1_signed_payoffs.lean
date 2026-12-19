-- Prove2me | Theorems.hex_82.hex_9a.Thm_ReputationExit_lemma_B1_signed_payoffs
-- name    : ReputationExit.lemma_B1_signed_payoffs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:32:18.444481+00:00
-- url     : https://prove2.me/theorems/829a3177-e110-5b7f-b9e5-c38647de0b0d
-- title:
--   Lemma B.1 for payoffs of any sign: $\liminf f_t<1\Rightarrow(1-\delta)\sum_t\delta^tv_t\prod_{s\le t}f_s\to0$
-- statement:
--   Lemma B.1 of the paper holds for payoff streams of arbitrary sign (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.1, Lemma B.1, p. 38).
--
--   **Statement.** Let $(f_t)_{t\ge0}\subseteq[0,1]$ be a sequence of per-period survival probabilities with
--
--   $$
--   \liminf_{t\to\infty} f_t<1 ,
--   $$
--
--   and let $(v_t)_{t\ge0}$ be any bounded sequence of real stage payoffs, $|v_t|\le B$ for all $t$. Then
--
--   $$
--   \lim_{\delta\to1^-}\;(1-\delta)\sum_{t=0}^{\infty}\delta^t\,v_t\prod_{s=0}^{t}f_s=0 .
--   $$
--
--   This is the source's Lemma B.1 verbatim: the source requires only that the payoffs be feasible, that is, bounded. The existing formalization `ReputationExit.lemma_B1` additionally assumes $v_t\ge0$, and this statement removes that hypothesis. The lemma explains why discounted average payoffs are uninformative in the patient limit when exit is endogenous: whenever survival is bounded away from $1$ infinitely often, the probability of still being in the game vanishes, so normalized payoffs vanish whatever the stage payoffs are.
--
--   **Formalization Note.** The limit is taken along $\delta\in(0,1)$, $\delta\to1$ (the filter `nhdsWithin 1 (Set.Ioo 0 1)`), exactly as in `ReputationExit.lemma_B1`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.1, Lemma B.1 and its proof, p. 38

import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false
open Filter Topology

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.1, Lemma B.1, p. 38, exactly as stated in the source ("for any feasible payoffs v_t"): if survival probabilities f_t ∈ [0,1] satisfy liminf f_t < 1, then for every bounded real payoff sequence v_t (of either sign) the normalized discounted payoff (1-δ) Σ δ^t v_t ∏_{s ≤ t} f_s tends to 0 as δ → 1. This removes the nonnegativity hypothesis on v_t of `ReputationExit.lemma_B1`. -/
theorem lemma_B1_signed_payoffs (f v : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, ∀ t, |v t| ≤ B)
    (hlim : liminf f atTop < 1) :
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by sorry

end ReputationExit
