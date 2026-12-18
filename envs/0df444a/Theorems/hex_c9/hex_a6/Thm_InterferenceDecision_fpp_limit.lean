-- Prove2me | Theorems.hex_c9.hex_a6.Thm_InterferenceDecision_fpp_limit
-- name    : InterferenceDecision.fpp_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:37.284311+00:00
-- url     : https://prove2.me/theorems/c9a6a9ce-9cde-5ce3-b78c-fb0e68ad7fca
-- title:
--   The level of the two-sided test is asymptotically α
-- statement:
--   Let $w_N$ be probability weights on finite outcome spaces and $T_N$ statistics with $T_N\Rightarrow N(0,1)$. Let $\alpha\in(0,1)$ and let $\Phi_{\alpha/2}$ be the upper $\alpha/2$-quantile of the standard normal law. Then
--
--   $$\mathbb P\big(|T_N|>\Phi_{\alpha/2}\big)\longrightarrow\alpha .$$
--
--   This is the last step of Theorem 4.2 and Corollary A.1: once the t-statistic is asymptotically standard normal, the false positive probability of the decision rule (15) converges to the nominal level.
-- source:
--   Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4, Theorem 4.2 (p. 23), Corollary A.1 (p. 51): FPP_N → α, decision rule (15)

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- The two-sided test at level `α`: if `T_N ⇒ N(0, 1)` then `P(|T_N| > Φ_{α/2}) → α`. -/
theorem fpp_limit {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ) (T : ∀ N, Ω N → ℝ)
    (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (hT : ConvInLaw w T (gaussianReal 0 1)) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun N => probOf (w N) (fun ω => stdNormalUpperQuantile (α / 2) < |T N ω|))
      atTop (𝓝 α) := by sorry

end InterferenceDecision
