-- Prove2me | Theorems.hex_4c.hex_3d.Thm_NullConeGravity_gaussian_cap_summable_iff_finiteDimensional
-- name    : NullConeGravity.gaussian_cap_summable_iff_finiteDimensional
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T19:11:05.568524+00:00
-- url     : https://prove2.me/theorems/4c3d68a8-6f66-5655-bc04-294270ba6a88
-- title:
--   When the Gaussian cap has finite total mass (§5.2)
-- statement:
--   Let $H$ be a complex Hilbert space with any Hilbert basis $(e_i)_{i\in I}$. On the clock window, write $s=\widehat{\mathscr A}/(4G_N\hbar)$ for the bounded self-adjoint dimensionless area. Fix a center $s_b\in\mathbb R$, a width $\sigma>0$, and a linear isometry $U$ into the outgoing Hilbert space. The Gaussian cap of Eqs. (5.23a) and (5.25), restricted to the clock window, is
--   $$C_b=U\exp(-s/2)\exp\!\left[-\frac{(s-s_b1)^2}{4\sigma^2}\right].$$
--   Its unnormalized squared column norms are summable precisely when the space is finite dimensional:
--   $$\sum_{i\in I}\|C_b e_i\|^2<\infty\quad\Longleftrightarrow\quad\dim_{\mathbb C}H<\infty.$$
--   The sum is over finite subsets directed by inclusion, so an uncountable index set is allowed. This criterion identifies the physical estimate needed to use a source-free reflected cap to establish finite dimensionality. The existence of that estimate for the four-dimensional gravitational preparation remains open.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, pp. 39–41, Eqs. (5.23a), (5.24), (5.25), and the lower bound in (5.30c), applied on the clock window. https://arxiv.org/html/2611.34924v1#S5.E25

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Positivity

open NormedSpace

theorem NullConeGravity.gaussian_cap_summable_iff_finiteDimensional {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (e : HilbertBasis ι ℂ H) (s : H →L[ℂ] H)
    (_hs : IsSelfAdjoint s) (center width : ℝ) (_hw : 0 < width)
    (U : H →ₗᵢ[ℂ] K) :
    let W := (-(1 / 2) : ℝ) • s
    let G := (-(1 / (4 * width ^ 2)) : ℝ) •
      (s - center • (1 : H →L[ℂ] H)) ^ 2
    (Summable fun i => ‖U (exp W (exp G (e i)))‖ ^ 2) ↔ FiniteDimensional ℂ H := by sorry
