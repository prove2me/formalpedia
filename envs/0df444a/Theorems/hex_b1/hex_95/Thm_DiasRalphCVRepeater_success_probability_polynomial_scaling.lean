-- Prove2me | Theorems.hex_b1.hex_95.Thm_DiasRalphCVRepeater_success_probability_polynomial_scaling
-- name    : DiasRalphCVRepeater.success_probability_polynomial_scaling
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:22.7209+00:00
-- url     : https://prove2.me/theorems/b195b47b-bb91-5c9b-a82e-775cbfe5ca10
-- title:
--   Polynomial scaling of the repeater success probability, eq. (4): $P_M=P^{\log_2(2M)}=(2M)^{\log_2P}$
-- statement:
--   For every $P\in(0,1]$ and every $k\in\mathbb N$, the repeater with $M=2^k$ links succeeds with probability $P_M=P^{k+1}$, one factor $P$ per level of concatenation. It satisfies
--   $$P_M=P^{\log_2(2M)}=(2M)^{\log_2P}.$$
--   Equivalently $P_M=(2M)^{-d}$ with $d=\log_2(1/P)\ge0$: the success probability decays polynomially, not exponentially, in the number of links.
--
--   Differences from the source:
--   - reading: 'if P is the success probability for one iteration … Fig. 2(b) … P², … Fig. 2(c) is P³. In general' → P_M := P^{k+1} for M = 2^k links (repeaterSuccess); reason: the paper's heralding count, one factor P per level of concatenation (M = 1, 2, 4 ↦ P, P², P³), under the standing assumption of ideal memories
--   - reading: 'a polynomial scaling of success probability with distance' → P_M = (2M)^{−d} with d = log₂(1/P) ≥ 0; reason: the distance is proportional to M; a power of 2M with a fixed exponent is the polynomial form
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Polynomial scaling of the success probability, eq. (4) (p. 3, unlabelled), p. 3

import Mathlib
import Definitions.hex_85.hex_46.Def_DiasRalphCVRepeater_RepeaterModel

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, eq. (4) (p. 3): for every `P ∈ (0,1]` and every `k`, the repeater with
`M = 2^k` links succeeds with probability `P_M = P^{k+1}` and
`P_M = P^{log₂(2M)} = (2M)^{log₂ P}`; equivalently `P_M = (2M)^{−d}` with `d = log₂(1/P) ≥ 0`,
a polynomial decay in the number of links. -/
theorem success_probability_polynomial_scaling (P : ℝ) (hP0 : 0 < P) (hP1 : P ≤ 1) (k : ℕ) :
    repeaterSuccess P k = P ^ Real.logb 2 (2 * (links k : ℝ)) ∧
    P ^ Real.logb 2 (2 * (links k : ℝ)) = (2 * (links k : ℝ)) ^ Real.logb 2 P ∧
    0 ≤ Real.logb 2 (1 / P) ∧
    repeaterSuccess P k = (2 * (links k : ℝ)) ^ (-Real.logb 2 (1 / P)) := by sorry

end DiasRalphCVRepeater
