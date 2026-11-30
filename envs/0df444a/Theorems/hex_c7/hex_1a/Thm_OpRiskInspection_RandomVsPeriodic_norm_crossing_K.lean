-- Prove2me | Theorems.hex_c7.hex_1a.Thm_OpRiskInspection_RandomVsPeriodic_norm_crossing_K
-- name    : OpRiskInspection.RandomVsPeriodic.norm_crossing_K
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:06.918184+00:00
-- url     : https://prove2.me/theorems/c71af27f-8562-5a58-ab69-0a6b208bf572
-- title:
--   Normalized Proposition 4: one inspection-cost threshold
-- statement:
--   Let $\beta>1$. Notation: $\psi(z)=z$ for $z\le1$ and $\psi(z)=1+\log z$ for $z\ge1$; $h(\varepsilon)=1/(e^{\varepsilon}-1)$; $C_R(\varepsilon)=\psi(\beta\varepsilon/(1+\varepsilon))$, $C_D^0(\varepsilon)=\beta(1-\varepsilon/(e^{\varepsilon}-1))$, $C_D^A(\varepsilon)=1-\varepsilon/(e^{\varepsilon}-1)+\psi(\beta(1-e^{-\varepsilon})/2)$ and $C_D=\min(C_D^0,C_D^A)$ (definition `OpRiskInspection_RandomVsPeriodic_Normalized`).
--
--   There is a threshold $k_0$ such that for every normalized inspection cost $k>0$:
--
--   1. if $k<k_0$, some $\varepsilon>0$ satisfies $C_D(\varepsilon)+k\,h(\varepsilon)<C_R(\varepsilon')+k\,h(\varepsilon')$ for all $\varepsilon'>0$;
--   2. if $k>k_0$, some $\varepsilon>0$ satisfies $C_R(\varepsilon)+k\,h(\varepsilon)<C_D(\varepsilon')+k\,h(\varepsilon')$ for all $\varepsilon'>0$.
--
--   This is Proposition 4 after the principal's problem has been reduced to choosing the normalized inspection interval $\varepsilon=r/v$: below the threshold the best periodic total cost is strictly below every random total cost, and above it the reverse holds.
-- source:
--   Kim and Xu, Operational Risk Management: Optimal Inspection Policy, SSRN 3491006 (July 2023), Proposition 4 p. 17 and its proof pp. ec30-ec33; payoff branches (EC.2), (EC.4) pp. ec5-ec6

import Mathlib
import Definitions.hex_dd.hex_1d.Def_OpRiskInspection_RandomVsPeriodic_Normalized

namespace OpRiskInspection.RandomVsPeriodic

/-- Normalized Proposition 4: a single threshold `k₀` on the normalized inspection cost `k`
separates the costs `k` where the periodic policy's optimal total cost is strictly smaller from
those where the random policy's is. -/
theorem norm_crossing_K (β : ℝ) (hβ : 1 < β) :
    ∃ k₀ : ℝ,
      (∀ k, 0 < k → k < k₀ → ∃ ε, 0 < ε ∧ ∀ ε', 0 < ε' →
        costD β ε + k * hInsp ε < costR β ε' + k * hInsp ε') ∧
      (∀ k, 0 < k → k₀ < k → ∃ ε, 0 < ε ∧ ∀ ε', 0 < ε' →
        costR β ε + k * hInsp ε < costD β ε' + k * hInsp ε') := by sorry

end OpRiskInspection.RandomVsPeriodic
