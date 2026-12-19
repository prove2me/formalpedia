-- Prove2me | Theorems.hex_57.hex_fd.Thm_ReputationExit_lemma_B1_exit_characterization
-- name    : ReputationExit.lemma_B1_exit_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:35:18.272684+00:00
-- url     : https://prove2.me/theorems/57fdeb00-7af6-5124-af65-3d56aaa1f7ea
-- title:
--   Lemma B.1 sharpened: normalized payoffs vanish for all bounded $v_t$ iff $\prod_{s\le t}f_s\to0$
-- statement:
--   The vanishing of normalized payoffs in Lemma B.1 is characterized exactly by almost-sure exit (generalization and converse of Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.1, Lemma B.1, p. 38).
--
--   **Statement.** Let $(f_t)_{t\ge0}\subseteq[0,1]$ be per-period survival probabilities, and write
--
--   $$
--   g_t=\prod_{s=0}^{t}f_s
--   $$
--
--   for the probability of surviving through period $t$. The following are equivalent:
--
--   1. for every bounded real payoff sequence $(v_t)$,
--   $$
--   \lim_{\delta\to1^-}(1-\delta)\sum_{t=0}^{\infty}\delta^t\,v_t\,g_t=0 ;
--   $$
--   2. $g_t\to0$ as $t\to\infty$.
--
--   Lemma B.1 assumes $\liminf_t f_t<1$. That forces $g_t\to0$, so Lemma B.1 is the special case (2) $\Rightarrow$ (1). The same holds for its variant with finite expected exit time ($\sum_t g_t<\infty$). The converse shows that almost-sure exit is also necessary. If survival does not vanish, so $g_t\to L>0$, then the constant payoff stream $v_t\equiv1$ has normalized discounted value tending to $L\neq0$. In this sense almost-sure exit is exactly the condition under which, as the paper puts it, discounted average payoffs stop being informative in the patient limit.
--
--   **Formalization Note.** The limit in $\delta$ is taken along $\delta\in(0,1)$, $\delta\to1$ (the filter `nhdsWithin 1 (Set.Ioo 0 1)`), as in `ReputationExit.lemma_B1`. Boundedness of $v$ is $\exists B,\ \forall t,\ |v_t|\le B$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.1, Lemma B.1 and the discussion before and after it, p. 38

import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false
open Filter Topology

namespace ReputationExit

/-- Generalization and converse of Luo, arXiv:2404.18884v8, Supplemental Appendix B.1, Lemma B.1, p. 38: for survival probabilities f_t ∈ [0,1], the normalized discounted payoff (1-δ) Σ δ^t v_t ∏_{s ≤ t} f_s tends to 0 as δ → 1 for every bounded payoff sequence v_t if and only if the survival probability ∏_{s ≤ t} f_s tends to 0, i.e. exit happens almost surely. Lemma B.1 (liminf f_t < 1) and its finite-expected-exit variant are special cases of the backward direction. -/
theorem lemma_B1_exit_characterization (f : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ v : ℕ → ℝ, (∃ B : ℝ, ∀ t, |v t| ≤ B) →
      Tendsto (fun δ : ℝ ↦
        (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0)) ↔
    Tendsto (fun t : ℕ => ∏ s ∈ Finset.range (t + 1), f s) atTop (nhds 0) := by sorry

end ReputationExit
