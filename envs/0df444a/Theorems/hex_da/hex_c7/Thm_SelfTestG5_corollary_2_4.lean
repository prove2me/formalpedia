-- Prove2me | Theorems.hex_da.hex_c7.Thm_SelfTestG5_corollary_2_4
-- name    : SelfTestG5.corollary_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T03:36:21.537416+00:00
-- url     : https://prove2.me/theorems/dac7855d-97a0-5653-b85d-9c32a2562b2b
-- title:
--   Corollary 2.4 (Unique perfect correlation) — every perfect strategy realizes $p_\star$
-- statement:
--   Every perfect finite-dimensional strategy for $G_5$ realizes the ideal correlation: for all $x,y,a,b$,
--
--   $$p(a,b|x,y)=\mathrm{Tr}[\rho(M_{a|x}\otimes N_{b|y})]=p_\star(a,b|x,y)=\frac{|u_{xa}^{\mathsf T}Dv_{yb}|^2}{17}.$$
--
--   Differences from the source:
--   - encoding: finite-dimensional strategy $(\rho, M, N)$ on Hilbert spaces $H_A$, $H_B$ → a `QuantumParallelRepetition.Strategy G5`; the conclusion is the complex equality $\mathrm{Tr}[\rho(M\otimes N)]=p_\star$; reason: every finite-dimensional Hilbert space is $\mathbb C^n$; $p$ is defined as the trace
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Corollary 2.4, p. 4

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Corollary 2.4 (Unique perfect correlation)** (arXiv:2609.24349v1, p. 4). Every perfect
finite-dimensional strategy for `G5` realizes `p(a, b | x, y) = Tr[ρ (M_{a|x} ⊗ N_{b|y})]
= p⋆(a, b | x, y) = |u_xaᵀ D v_yb|² / 17` for all `x, y, a, b`. -/
theorem corollary_2_4 (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1) :
    ∀ x y a b, Matrix.trace (S.state.matrix *
        ((S.aliceMeasurement x).effect a ⊗ₖ (S.bobMeasurement y).effect b)) =
      ((pStar x y a b : ℝ) : ℂ) := by sorry

end SelfTestG5
