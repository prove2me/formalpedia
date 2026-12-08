-- Prove2me | Theorems.hex_4a.hex_0c.Thm_BNSNoisyChannel_convexity
-- name    : BNSNoisyChannel.convexity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:08.010525+00:00
-- url     : https://prove2.me/theorems/4a0cb907-f305-5514-9479-b20c6d13e4d0
-- title:
--   Corollary (convexity theorem for coherent information), Eq. (7.25)
-- statement:
--   Let $\mathcal E_i$ ($i$ in a finite index set) be trace-preserving operations and $p_i\ge0$ with $\sum_ip_i=1$. Then for every density operator $\rho$,
--   $$I\Big(\rho,\sum_ip_i\mathcal E_i\Big)\le\sum_ip_i\,I(\rho,\mathcal E_i).$$
--
--   Differences from the source:
--   - generalization: operations E_i on a d-dimensional Q with Q′ also d-dimensional (convention, p. 3) → E_i from C^a to an arbitrary finite output space C^b; reason: the paper states (p. 14) that all its results go through for different input and output spaces; equal spaces are the paper's case, so the statement specializes to it
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Corollary (convexity theorem for coherent information), p. 11

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. VII B, Corollary (convexity theorem for coherent information), Eq. (7.25), p. 11: if
`E = Σᵢ pᵢ Eᵢ` is a convex combination (`pᵢ ≥ 0`, `Σ pᵢ = 1`) of trace-preserving operations `Eᵢ`,
then `I(ρ, Σᵢ pᵢ Eᵢ) ≤ Σᵢ pᵢ I(ρ, Eᵢ)` for every density `ρ`. -/
theorem convexity {a b ι : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype ι] (E : ι → Op a b) (hE : ∀ i, IsChannel (E i)) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (ρ : Matrix a a ℂ) (hρ : IsDensity ρ) :
    coherentInfo ρ (∑ i, (p i : ℂ) • E i) ≤ ∑ i, p i * coherentInfo ρ (E i) := by sorry

end BNSNoisyChannel
