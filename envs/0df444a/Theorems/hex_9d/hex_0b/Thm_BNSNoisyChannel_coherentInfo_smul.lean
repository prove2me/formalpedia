-- Prove2me | Theorems.hex_9d.hex_0b.Thm_BNSNoisyChannel_coherentInfo_smul
-- name    : BNSNoisyChannel.coherentInfo_smul
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:06.759561+00:00
-- url     : https://prove2.me/theorems/9d0b0379-28e0-5f61-9556-c4d0b6753318
-- title:
--   Eq. (7.23) (corrected: $\lambda>0$) — $I(\rho,\lambda\mathcal E)=I(\rho,\mathcal E)$
-- statement:
--   For every quantum operation $\mathcal E$, density operator $\rho$ with $\operatorname{tr}\mathcal E(\rho)>0$ and every $\lambda>0$,
--   $$I(\rho,\lambda\mathcal E)=I(\rho,\mathcal E).$$
--
--   Differences from the source:
--   - correction: 'for any quantum operation E and non-negative lambda' → lambda > 0; reason: at lambda = 0 both normalizations in (7.3) are 0/0, so I(rho, 0 E) is undefined (in Lean it is 0, which differs from I(rho, E) whenever I(rho, E) != 0); every positive lambda keeps the paper's claim
--   - encoding: I(rho, E) for a quantum operation → hypothesis tr E(rho) > 0; reason: the coherent information (7.3) divides by tr E(rho); the hypothesis excludes only the case where it is undefined
--   - generalization: quantum operation E on a d-dimensional Q with Q′ also d-dimensional (convention, p. 3) → E from C^a to an arbitrary finite output space C^b; reason: the paper states (p. 14) that all its results go through for different input and output spaces; equal spaces are the paper's case, so the statement specializes to it
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Eq. (7.23): I(ρ, λE) = I(ρ, E) (Sec. VII B), p. 10

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. VII B, Eq. (7.23), p. 10: for every quantum operation `E`, density operator `ρ` with
`tr E(ρ) > 0` and every `λ > 0`, `I(ρ, λE) = I(ρ, E)` (printed "non-negative λ"; at `λ = 0` both
normalizations are `0/0`). -/
theorem coherentInfo_smul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E : Op a b) (hE : IsQuantumOperation E) (ρ : Matrix a a ℂ) (hρ : IsDensity ρ)
    (hpos : 0 < (E ρ).trace.re) (t : ℝ) (ht : 0 < t) :
    coherentInfo ρ ((t : ℂ) • E) = coherentInfo ρ E := by sorry

end BNSNoisyChannel
