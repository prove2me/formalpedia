-- Prove2me | Theorems.hex_90.hex_24.Thm_CalibMechDesign_observation_1
-- name    : CalibMechDesign.observation_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:53:33.853474+00:00
-- url     : https://prove2.me/theorems/90249c98-c5aa-5942-b948-c78964eb6b82
-- title:
--   Observation 1 — a state-by-state monotone Myersonian optimum gives W^D_cal = W^D_My
-- statement:
--   In the screening model of Section 4.1, suppose $u(q,\theta,\omega)$ is supermodular in $(q,\theta)$ for all $\omega\in\Omega$. If the allocation rule of an optimal deterministic Myersonian mechanism (IC and IR on average over $\omega\sim\mu_0$, with designer payoff $W^D_{\rm My}$) satisfies monotonicity state by state ($q^*(\cdot,\omega)$ nondecreasing on $\Theta$ for every $\omega$), then the optimal deterministic calibrated payoff equals the optimal deterministic Myersonian payoff: $W^D_{\rm cal}=W^D_{\rm My}$.
--
--   Differences from the source:
--   - reading: the allocation rule in the Myersonian benchmark → an optimal deterministic Myersonian mechanism (q*,t*), i.e. one whose payoff equals W^D_My; reason: the comparison on PDF 24 is between optimal deterministic mechanisms
--   - reading: W^D_My, W^D_cal written as the J-programs (10) → W^D_My and W^D_cal defined as the optimal deterministic Myersonian and calibrated payoffs; reason: (10) is the paper's representation of these optimal payoffs under supermodularity (PDF 24); defining them as payoffs keeps the observation's content
--   - encoding: expectations and optimal values → measurable mechanisms with integrable payoffs; values as sSup in EReal; reason: definedness; no supremum changes
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Observation 1, p. 23 (PDF 24)

import Mathlib
import Definitions.hex_17.hex_19.Def_CalibMechDesign_Screening

namespace CalibMechDesign

open Set MeasureTheory

/-- **Observation 1** (Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2,
Observation 1, p. 23 (PDF 24)). Suppose `u(q,θ,ω)` is supermodular in `(q,θ)` for all `ω ∈ Ω`.
Then, if the allocation rule in the Myersonian benchmark satisfies monotonicity state-by-state,
`W^D_cal = W^D_My`.

**Formalization Note.** Deterministic mechanisms (Section 4.2 focuses on them). "The allocation
rule in the Myersonian benchmark" is an optimal deterministic Myersonian mechanism `(q*, t*)`
(IC and IR on average over `ω`, payoff `= W^D_My`); the hypothesis is that `q*(·,ω)` is
nondecreasing on `Θ` for every `ω`. `W^D_cal` and `W^D_My` are the optimal deterministic
calibrated and Myersonian payoffs (suprema in `EReal`). -/
theorem observation_1 {Ω : Type*} [Fintype Ω] (P : Screening Ω) (hP : P.Standing)
    (hsm : P.SupermodularU) (m : MyMech Ω) (hm : m.Admissible P) (hdet : m.IsDet)
    (hic : m.ICIR P) (hopt : (m.value P : EReal) = P.WDMy)
    (hmono : ∀ ω, ∃ q : ℝ → ℝ, (∀ θ, m.ξ θ ω = Measure.dirac (q θ)) ∧
      MonotoneOn q (Icc P.θl P.θh)) :
    P.WDcal = P.WDMy := by sorry

end CalibMechDesign
