-- Prove2me | Theorems.hex_99.hex_e7.Thm_BNSNoisyChannel_generalized_convexity
-- name    : BNSNoisyChannel.generalized_convexity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:06.033499+00:00
-- url     : https://prove2.me/theorems/99e71d46-1e26-5474-b9d0-afa7b5e6ec24
-- title:
--   Theorem (generalized convexity theorem for coherent information), Eq. (7.24)
-- statement:
--   Let $\mathcal E_i$ ($i$ in a finite index set) be quantum operations from $\mathbb C^a$ to $\mathbb C^b$ and $\rho$ a density operator with $\operatorname{tr}\big(\sum_i\mathcal E_i(\rho)\big)>0$. Then
--   $$I\Big(\rho,\sum_i\mathcal E_i\Big)\le\frac{\sum_i\operatorname{tr}(\mathcal E_i(\rho))\,I(\rho,\mathcal E_i)}{\operatorname{tr}\big(\sum_i\mathcal E_i(\rho)\big)},$$
--   a term with $\operatorname{tr}\mathcal E_i(\rho)=0$ counting as $0$.
--
--   Differences from the source:
--   - encoding: I(rho, sum_i E_i) and the terms tr(E_i(rho)) I(rho, E_i) → hypothesis tr(sum_i E_i(rho)) > 0; a term with tr E_i(rho) = 0 is 0 (the product with the zero trace); reason: (7.3) and (7.24) divide by these traces; the hypothesis excludes only undefined cases and zero-weight terms carry no information
--   - generalization: operations E_i on a d-dimensional Q with Q′ also d-dimensional (convention, p. 3) → E_i from C^a to an arbitrary finite output space C^b; reason: the paper states (p. 14) that all its results go through for different input and output spaces; equal spaces are the paper's case, so the statement specializes to it
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Theorem (generalized convexity theorem for coherent information), p. 11

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. VII B, Theorem (generalized convexity theorem for coherent information), Eq. (7.24),
p. 11: for a finite family of quantum operations `Eᵢ` and a density `ρ` with
`tr(Σᵢ Eᵢ(ρ)) > 0`,
`I(ρ, Σᵢ Eᵢ) ≤ Σᵢ tr(Eᵢ(ρ)) I(ρ, Eᵢ) / tr(Σᵢ Eᵢ(ρ))` (a term with `tr Eᵢ(ρ) = 0` counts as `0`). -/
theorem generalized_convexity {a b ι : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype ι] (E : ι → Op a b) (hE : ∀ i, IsQuantumOperation (E i))
    (ρ : Matrix a a ℂ) (hρ : IsDensity ρ) (hpos : 0 < ((∑ i, E i) ρ).trace.re) :
    coherentInfo ρ (∑ i, E i) ≤
      (∑ i, (E i ρ).trace.re * coherentInfo ρ (E i)) / ((∑ i, E i) ρ).trace.re := by sorry

end BNSNoisyChannel
