-- Prove2me | Theorems.hex_80.hex_da.Thm_CoupledMinMaxHardness_theorem_3_4
-- name    : CoupledMinMaxHardness.theorem_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:45.628316+00:00
-- url     : https://prove2.me/theorems/80da9828-21e9-5314-9197-882371b6479e
-- title:
--   Theorem 3.4 — for a constant ρ* > 0, ρ*-approximate LinVI is PPAD-complete, also with ∥D∥₁, ∥D∥∞ ≤ 1 and single-component deviations
-- statement:
--   There is a constant $\rho^*>0$ such that (a) finding a $\rho^*$-approximate solution of LinVI — given $D\in[-1,1]^{d\times d}$ and $c\in[-1,1]^d$ (rational), find $z\in[0,1]^d$ with $(Dz+c)^\top(z'-z)\ge-\rho^*$ for all $z'\in[0,1]^d$ — is PPAD-complete, and (b) the same problem restricted to $\|D\|_1\le1$, $\|D\|_\infty\le1$, where it suffices to find $z\in[0,1]^d$ with $(Dz+c)_i(z'_i-z_i)\ge-\rho^*$ for all $i\in[d]$ and $z'_i\in[0,1]$, is PPAD-complete.
--
--   Differences from the source:
--   - encoding: a ρ*-approximation to LinVI (Problem 10 takes ϵ > 0 as input) → the search problem with ϵ fixed to the constant ρ* > 0, which is not part of the input; reason: the theorem fixes the accuracy to the universal constant ρ*
--   - encoding: PPAD-complete → PPADComplete: membership in the published QuasiStrictNE.PPAD and the published CEPolytopeHard.PPADHard; reason: the definitions of Appendix A (p. 24)
-- source:
--   arXiv:2411.03248v3, Theorem 3.4, p. 15 (proof p. 44)

import Mathlib
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Theorem 3.4** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Theorem 3.4,
p. 15, proved p. 44). "There exists a constant ρ∗ such that finding an ρ∗-approximation to LinVI is
PPAD-complete. Moreover, the same result holds even when restricting to deviations along a single
component and restricting to ∥D∥₁ ≤ 1 and ∥D∥∞ ≤ 1, i.e., finding a z such that
(Dz + c)ᵢ · (z′ᵢ − zᵢ) ≥ −ρ∗ ∀i ∈ [d], z′ᵢ ∈ [0, 1]."

There is a constant `ρ∗ > 0` such that LinVI with accuracy `ρ∗` (`D ∈ [−1,1]^{d×d}`,
`c ∈ [−1,1]^d`, answers `z ∈ [0,1]^d` with `(Dz + c)ᵀ(z′ − z) ≥ −ρ∗` for all `z′ ∈ [0,1]^d`) is
PPAD-complete, and so is its restriction to `∥D∥₁ ≤ 1`, `∥D∥∞ ≤ 1` with single-component
deviations.

**Formalization Note** `ρ∗` is a fixed constant, not part of the input; `PPADComplete` is membership
in the published `QuasiStrictNE.PPAD` together with the published `CEPolytopeHard.PPADHard`. -/
theorem theorem_3_4 :
    ∃ ρ : ℝ, 0 < ρ ∧ PPADComplete (linVI ρ) ∧ PPADComplete (linVICoord ρ) := by sorry

end CoupledMinMaxHardness
