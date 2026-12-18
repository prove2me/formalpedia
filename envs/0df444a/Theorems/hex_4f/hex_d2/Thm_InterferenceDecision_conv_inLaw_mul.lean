-- Prove2me | Theorems.hex_4f.hex_d2.Thm_InterferenceDecision_conv_inLaw_mul
-- name    : InterferenceDecision.conv_inLaw_mul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:38.881548+00:00
-- url     : https://prove2.me/theorems/4fd295e5-1589-556b-a6dc-af3038e010b7
-- title:
--   Slutsky's lemma (product form) for finite laws
-- statement:
--   Let $w_N$ be probability weights on finite outcome spaces, $U_N, R_N$ real statistics, $\mu$ a probability measure on $\mathbb R$ and $r\in\mathbb R$. If $U_N\Rightarrow\mu$ and $R_N\to_p r$, then
--
--   $$U_N R_N\Rightarrow \mu\circ(x\mapsto xr)^{-1},$$
--
--   the law of $rU$ for $U\sim\mu$. This is the step that turns $\sqrt N\,\widehat{GTE}_N\Rightarrow N(0,\sigma^2)$ and $N\widehat{Var}_N\to_p\sigma^2$ into $\hat T_N\Rightarrow N(0,1)$.
-- source:
--   Slutsky's lemma (e.g. van der Vaart, Asymptotic Statistics, Lemma 2.8); used for T_N in Theorem 4.2 of Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Slutsky's lemma (product form) for finite laws: if `U_N ⇒ μ` and `R_N →p r`, then
`U_N R_N ⇒ μ ∘ (x ↦ x r)⁻¹`. -/
theorem conv_inLaw_mul {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (U R : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (hU : ConvInLaw w U μ) (hR : ConvInProb w R r) :
    ConvInLaw w (fun N ω => U N ω * R N ω) (μ.map (fun x => x * r)) := by sorry

end InterferenceDecision
