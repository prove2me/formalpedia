-- Prove2me | Theorems.hex_80.hex_9f.Thm_ProphetLDP_proposition_4_3
-- name    : ProphetLDP.proposition_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:30.926327+00:00
-- url     : https://prove2.me/theorems/809fb062-3cb1-596f-9914-4c4d608fdb50
-- title:
--   Proposition 4.3 — R_{w,ε} attains max_Q J_w(Q) = max(E[X], w, E[φ(X,w)])
-- statement:
--   Let $\varepsilon\ge0$, $X\sim F$ a non-negative value with finite mean, $w\ge0$, $\varphi$ as in (13) and $R_{w,\varepsilon}$ as in (14). Then $R_{w,\varepsilon}$ is an $\varepsilon$-LDP mechanism, it attains the maximum of $J_w$ over $\mathcal Q_\varepsilon$:
--   $$\sup_{Q\in\mathcal Q_\varepsilon}J_w(Q)=J_w(R_{w,\varepsilon}),$$
--   and $J_w(R_{w,\varepsilon})=\max\big(\mathbb E[X],w,\mathbb E[\varphi(X,w)]\big)$ (eq. (15)).
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: R_{w,ε} achieves the maximum of J_w → IsLDP ε (R ε F w) ∧ oneStepSup ε F w = J F (R ε F w) w; reason: 'achieves the maximum' = belongs to Q_ε and its value equals the supremum over Q_ε
--   - encoding: max over mechanisms Q ∈ Q_ε (and over stopping rules) → supremum (⨆) in [0, ∞] over ε-LDP Markov kernels into any measurable space Ω : Type, one Ω shared by all users; reason: a family of output spaces embeds in its disjoint union; attainment is stated where the paper claims it
--   - encoding: real expectations and ratios → lower integrals and ratios in [0, ∞] (ℝ≥0∞), constants embedded by ENNReal.ofReal; reason: all values are finite under InClass, so these are the real quantities
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 4.3, p. 10

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_d2.hex_91.Def_ProphetLDP_J
import Definitions.hex_78.hex_e5.Def_ProphetLDP_Wseq

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Proposition 4.3** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Proposition 4.3, p. 10, PDF 11).

"Define `φ(x, w) := e^ε/(1+e^ε) max(x, w) + 1/(1+e^ε) min(x, w)`, for `x, w ≥ 0` (13). Let `X ∼ F`, and `Q ↦ J_w(Q)`
the objective in Equation (12). The mechanism `R_{w,ε}` (14) achieves the maximum of `J_w` and
`J_w(R_{w,ε}) = max(E[X], w, E[φ(X, w)])` (15)."

**Formalization Note.** `F` is a value law (non-negative, finite mean), `w ≥ 0`, `ε ≥ 0`.
"Achieves the maximum" is stated as: `R_{w,ε}` is an `ε`-LDP mechanism and its value equals
`oneStepSup ε F w = sup_{Q ∈ Q_ε} J_w(Q)`, the supremum over mechanisms with any output space
`Ω : Type`. Expectations are in `[0, ∞]`; all three are finite here. -/
theorem proposition_4_3 (ε : ℝ) (hε : 0 ≤ ε) (F : Measure ℝ≥0) (hF : IsValueLaw F) (w : ℝ≥0) :
    IsLDP ε (R ε F w) ∧
      oneStepSup ε F w = J F (R ε F w) w ∧
      J F (R ε F w) w = max (max (mean F) (w : ℝ≥0∞)) (∫⁻ x, phi ε x w ∂F) := by sorry

end ProphetLDP
