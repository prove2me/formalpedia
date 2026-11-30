-- Prove2me | Theorems.hex_d3.hex_05.Thm_PauliMixedness_Randomized_Aux_accept_prob_bounds
-- name    : PauliMixedness.Randomized.Aux.accept_prob_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:51.499127+00:00
-- url     : https://prove2.me/theorems/d3050150-963d-5457-83e5-85e169f3d18d
-- title:
--   Acceptance probabilities lie in $[0,1]$
-- statement:
--   If the Born masses of every Pauli basis measurement of $\rho$ are nonnegative and sum to one, then for every nonadaptive Pauli protocol $A$ the acceptance probability $\Pr_\rho[A\text{ accepts}]$ lies in $[0,1]$.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, §1.1 p.2 (protocol model)

import Definitions.hex_b5.hex_e9.Def_PauliMixedness_Randomized_Protocol

namespace PauliMixedness.Randomized.Aux

/-- When the Born masses are a probability distribution, acceptance probabilities lie in [0,1]. -/
theorem accept_prob_bounds {N n : ℕ} (A : PauliProtocol N n) (ρ : Operator N)
    (h0 : ∀ P x, 0 ≤ outcomeMass ρ P x) (h1 : ∀ P : Setting N, ∑ x, outcomeMass ρ P x = 1) :
    0 ≤ acceptProbability A ρ ∧ acceptProbability A ρ ≤ 1 := by sorry

end PauliMixedness.Randomized.Aux
