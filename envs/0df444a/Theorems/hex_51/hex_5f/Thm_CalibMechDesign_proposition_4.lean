-- Prove2me | Theorems.hex_51.hex_5f.Thm_CalibMechDesign_proposition_4
-- name    : CalibMechDesign.proposition_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:53:31.27699+00:00
-- url     : https://prove2.me/theorems/515f15fd-e73e-5fe5-913c-93280cd95770
-- title:
--   Proposition 4 — supermodular virtual surplus: no gap between Myersonian and calibrated payoffs
-- statement:
--   In the screening model of Section 4.2 (Section 4.1's assumptions with $u(\cdot,\cdot,\omega)$ supermodular in $(q,\theta)$ for every $\omega$), suppose the virtual surplus $J((q,\theta,\omega);F)=w+u-u_2\frac{1-F(\theta)}{f(\theta)}$ is supermodular in $(q,\theta)$ for all $\omega$. Then the designer's payoffs under the optimal Myersonian and calibrated mechanisms coincide: $W_{\rm cal}=W_{\rm My}$ (randomized mechanisms allowed on both sides).
--
--   Differences from the source:
--   - reading: Proposition 4's hypothesis: J supermodular → J supermodular and u(·,·,ω) supermodular in (q,θ) for every ω; reason: Proposition 4 is derived from Equations (10)–(11), which the paper states 'when u(q,θ,ω) is supermodular in (q,θ) for all ω' (p. 23, PDF 24); this is the section's standing setting, and the argument (monotone q_rel implemented state by state) uses it; instances with non-supermodular u are outside the section
--   - reading: J supermodular in (q,θ) → the supermodularity inequalities of J at points where J is defined (u(q,·,ω) differentiable at θ and f(θ) > 0); reason: u₂ exists only almost everywhere (p. 19) and J divides by f(θ)
--   - encoding: lotteries over A → a q-lottery ξ and the expected transfer; reason: quasilinearity (footnote 26)
--   - encoding: expectations and optimal values → measurable mechanisms with integrable payoffs; W_cal, W_My as sSup in EReal; reason: definedness; no supremum changes
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Proposition 4, p. 24 (PDF 25)

import Mathlib
import Definitions.hex_17.hex_19.Def_CalibMechDesign_Screening

namespace CalibMechDesign

/-- **Proposition 4** (Sufficient condition for no gap; Doval and Smolin, Calibrated Mechanism
Design, arXiv:2512.17858v2, Proposition 4, p. 24 (PDF 25)). Suppose the virtual surplus
`J((q,θ,ω);F)` is supermodular in `(q,θ)` for all `ω`. Then the designer's payoffs under the
optimal Myersonian and calibrated mechanisms coincide: `W_cal = W_My`.

**Formalization Note.** Randomized mechanisms on both sides (`W_My` is `OPT_My` with
`ξ : Θ × Ω → Δ([0,q̄])`; `W_cal` is over all calibrated mechanisms), as suprema in `EReal`.
The setting is that of Section 4.2, where `u(·,·,ω)` is supermodular in `(q,θ)` for every `ω`
(the hypothesis under which (10) and (11) are derived, p. 23). `J` uses `u₂ = ∂u/∂θ`; the
supermodularity of `J` is required where `J` is defined (`u(q,·,ω)` differentiable at `θ`,
`f(θ) > 0`). -/
theorem proposition_4 {Ω : Type*} [Fintype Ω] (P : Screening Ω) (hP : P.Standing)
    (hsm : P.SupermodularU) (hJ : P.SupermodularJ) :
    P.Wcal = P.WMy := by sorry

end CalibMechDesign
