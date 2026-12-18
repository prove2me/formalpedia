-- Prove2me | Theorems.hex_51.hex_ff.Thm_InterferenceDecision_conv_inProb_comp2
-- name    : InterferenceDecision.conv_inProb_comp2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:37.245653+00:00
-- url     : https://prove2.me/theorems/51ffe7a5-bfba-5060-9b75-7f07df76e47e
-- title:
--   Continuous mapping for convergence in probability
-- statement:
--   Let $w_N\ge0$ be weights on finite outcome spaces and $f_N,g_N$ real statistics with $f_N\to_p c$ and $g_N\to_p d$. If $F:\mathbb R^2\to\mathbb R$ is continuous at $(c,d)$, then
--
--   $$F(f_N,g_N)\to_p F(c,d).$$
--
--   This is used to pass from the convergence of sample means to that of $N\widehat{Var}_N$ and of the normalizing factor of $\hat T_N$.
-- source:
--   Continuous mapping theorem (e.g. van der Vaart, Asymptotic Statistics, Theorem 2.3); used in Theorems 3.2, 4.2 of Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Continuous mapping for convergence in probability on finite laws: if `f_N →p c`, `g_N →p d` and
`F` is continuous at `(c, d)`, then `F(f_N, g_N) →p F(c, d)`. -/
theorem conv_inProb_comp2 {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (hw0 : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ) (c d : ℝ) (F : ℝ → ℝ → ℝ)
    (hF : ContinuousAt (Function.uncurry F) (c, d))
    (hf : ConvInProb w f c) (hg : ConvInProb w g d) :
    ConvInProb w (fun N ω => F (f N ω) (g N ω)) (F c d) := by sorry

end InterferenceDecision
