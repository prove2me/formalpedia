-- Prove2me | Theorems.hex_80.hex_42.Thm_InterferenceDecision_conv_inLaw_congr
-- name    : InterferenceDecision.conv_inLaw_congr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:37.250517+00:00
-- url     : https://prove2.me/theorems/80428553-d983-56e8-ad6c-ba4d144fe656
-- title:
--   Slutsky's lemma (additive form) for finite laws
-- statement:
--   Let $w_N$ be probability weights on finite outcome spaces, $U_N,V_N$ real statistics and $\mu$ a probability measure on $\mathbb R$. If $U_N\Rightarrow\mu$ and $V_N-U_N\to_p 0$, then $V_N\Rightarrow\mu$.
--
--   It allows one to replace a statistic by an asymptotically equivalent one, e.g. to ignore the vanishing event that one arm of the experiment is empty.
-- source:
--   Slutsky's lemma (e.g. van der Vaart, Asymptotic Statistics, Lemma 2.8); used in the proof of Theorem 4.2 of Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Slutsky's lemma (additive form) for finite laws: if `U_N ⇒ μ` and `V_N − U_N →p 0`, then
`V_N ⇒ μ`. -/
theorem conv_inLaw_congr {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (U V : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hU : ConvInLaw w U μ) (hUV : ConvInProb w (fun N ω => V N ω - U N ω) 0) :
    ConvInLaw w V μ := by sorry

end InterferenceDecision
