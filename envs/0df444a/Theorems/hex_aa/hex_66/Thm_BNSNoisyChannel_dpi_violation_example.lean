-- Prove2me | Theorems.hex_aa.hex_66.Thm_BNSNoisyChannel_dpi_violation_example
-- name    : BNSNoisyChannel.dpi_violation_example
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:37.409107+00:00
-- url     : https://prove2.me/theorems/aa66fb91-f505-5128-b461-a3ad0952d0f7
-- title:
--   Example (Sec. VII A) — the non-trace-preserving $P_{12}\cdot P_{12}$ has $I(\rho_p,\mathcal E)=1>S(\rho_p)$ for small $p$
-- statement:
--   On $\mathbb C^3$ let $\mathcal E(X)=P_{12}XP_{12}$ and $\rho_p=\frac p2P_{12}+(1-p)P_3$. Then $\mathcal E$ is a quantum operation that is not trace-preserving; for every $p\in(0,1)$, $\rho_p$ is a density operator with $I(\rho_p,\mathcal E)=1$; $S(\rho_p)\to0$ as $p\to0^+$; and there is $p_0\in(0,1]$ with $S(\rho_p)<I(\rho_p,\mathcal E)$ for every $p\in(0,p_0)$. So the first data-processing inequality $S(\rho)\ge I(\rho,\mathcal E)$ fails for non-trace-preserving operations.
--
--   Differences from the source:
--   - reading: 'by choosing p small enough we can make S(rho) ≈ 0, but I(rho, E) = 1, so ... does not obey the data processing inequality' → E is a quantum operation and not trace-preserving; I(rho_p, E) = 1 for all p in (0,1); S(rho_p) → 0 as p → 0+; S(rho_p) < I(rho_p, E) for all p in (0, p0) for some p0 in (0, 1]; reason: the explicit claims behind the sentence: the value of I, the limit of S, and the violation of S(rho) >= I(rho, E)
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Example (Sec. VII A, PDF 10): a non-trace-preserving operation violating S(ρ) ≥ I(ρ,E), p. 10

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_08.hex_9c.Def_BNSNoisyChannel_Examples

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. VII A, p. 10 (example after (7.15)): on `ℂ³`, `E(X) = P₁₂ X P₁₂` is a quantum operation
that is not trace-preserving; for every `p ∈ (0, 1)`, `ρ_p = (p/2) P₁₂ + (1 − p) P₃` is a density
operator with `I(ρ_p, E) = 1`; `S(ρ_p) → 0` as `p → 0⁺`; hence `S(ρ_p) < I(ρ_p, E)` for all
sufficiently small `p > 0`, so the first data-processing inequality `S(ρ) ≥ I(ρ, E)` fails. -/
theorem dpi_violation_example :
    IsQuantumOperation projOp12 ∧ ¬ IsChannel projOp12 ∧
    (∀ p : ℝ, 0 < p → p < 1 → IsDensity (rhoP p) ∧ coherentInfo (rhoP p) projOp12 = 1) ∧
    Tendsto (fun p : ℝ => entropy (rhoP p)) (𝓝[>] 0) (𝓝 0) ∧
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧
      ∀ p : ℝ, 0 < p → p < p₀ → entropy (rhoP p) < coherentInfo (rhoP p) projOp12 := by sorry

end BNSNoisyChannel
