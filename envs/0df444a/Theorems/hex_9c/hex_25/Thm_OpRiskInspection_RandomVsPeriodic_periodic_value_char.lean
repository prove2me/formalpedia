-- Prove2me | Theorems.hex_9c.hex_25.Thm_OpRiskInspection_RandomVsPeriodic_periodic_value_char
-- name    : OpRiskInspection.RandomVsPeriodic.periodic_value_char
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:07.584506+00:00
-- url     : https://prove2.me/theorems/9c254741-d59d-5c49-baa0-c36f715a58e3
-- title:
--   Achievable payoffs of periodic inspection in normalized form
-- statement:
--   Under the standing assumptions, fix an inspection cost $K>0$ and write $\beta=L\lambda/(cr)$, $k=Kr/c$. Notation: $\psi(z)=z$ for $z\le1$ and $\psi(z)=1+\log z$ for $z\ge1$; $h(\varepsilon)=1/(e^{\varepsilon}-1)$; $C_R(\varepsilon)=\psi(\beta\varepsilon/(1+\varepsilon))$, $C_D^0(\varepsilon)=\beta(1-\varepsilon/(e^{\varepsilon}-1))$, $C_D^A(\varepsilon)=1-\varepsilon/(e^{\varepsilon}-1)+\psi(\beta(1-e^{-\varepsilon})/2)$ and $C_D=\min(C_D^0,C_D^A)$ (definition `OpRiskInspection_RandomVsPeriodic_Normalized`).
--
--   For the periodic inspection law (intervals of length $1/v$):
--
--   1. every achievable principal payoff $x$ satisfies, for some $\varepsilon>0$,
--   $$x\le\frac{\bar\mu-c\,\big(C_D(\varepsilon)+k\,h(\varepsilon)\big)}{r};$$
--   2. for every $\varepsilon>0$ the value $\big(\bar\mu-c\,(C_D(\varepsilon)+k\,h(\varepsilon))\big)/r$ is an achievable payoff (attained at frequency $v=r/\varepsilon$, with the agent's best response and binding participation).
--
--   The periodic payoff over the three effort regimes of (EC.4) is maximized over the penalty either at zero effort or with effort induced through the whole cycle; this statement records that optimization.
-- source:
--   Kim and Xu, Operational Risk Management: Optimal Inspection Policy, SSRN 3491006 (July 2023), Proposition 4 p. 17 and its proof pp. ec30-ec33; payoff branches (EC.2), (EC.4) pp. ec5-ec6

import Mathlib
import Definitions.hex_dd.hex_1d.Def_OpRiskInspection_RandomVsPeriodic_Normalized

namespace OpRiskInspection.RandomVsPeriodic

/-- Achievable payoffs of the periodic policy, in normalized form with `ε = r/v`,
`β = Lλ/(cr)` and `k = Kr/c`: every achievable payoff is bounded by the normalized optimal
value at some `ε`, and that value is achievable for every `ε > 0`. -/
theorem periodic_value_char (p : Params) (hp : Standing p) (K : ℝ) (hK : 0 < K) :
    (∀ x, Achievable p K periodicLaw x → ∃ ε, 0 < ε ∧
      x ≤ (mubar p - p.c * (costD (betaN p) ε + (K * p.r / p.c) * hInsp ε)) / p.r) ∧
    (∀ ε, 0 < ε → Achievable p K periodicLaw
      ((mubar p - p.c * (costD (betaN p) ε + (K * p.r / p.c) * hInsp ε)) / p.r)) := by sorry

end OpRiskInspection.RandomVsPeriodic
