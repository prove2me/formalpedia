-- Prove2me | Theorems.hex_ba.hex_b7.Thm_MonotoneMVJump_Compare_eq_41
-- name    : MonotoneMVJump.Compare.eq_41
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:36:08.241704+00:00
-- url     : https://prove2.me/theorems/bab7743b-d18f-5013-bd82-ed057ba59dd5
-- title:
--   (41), p. 26 — $H$ solves the Feynman–Kac equation for $\mathbb E[R_T]$
-- statement:
--   Let $G=-e^{F}$ solve (20) in the bounded class of the paper, let $H=-1/G$, and let
--   $$\zeta(z,s)=-\frac{\mu(z)-r+\sigma(z)b(z)\rho_W\,H_z(z,s)/H(z,s)}{\Sigma(z)}$$
--   be the coefficient of the process $R$ in (38). Under the standing assumptions of the market ($\rho_W^2+\bar\rho_W^2=1$, $\Sigma>0$), for every $z\in\mathbb R$ and $s\in(0,T)$,
--   $$H_t+H_z\big(a+\rho_W b\,\zeta\,\sigma\big)+\tfrac12 b^2H_{zz}+H\,\zeta\,(\mu-r)=0,$$
--   where $a,b,\sigma,\mu$ are evaluated at $z$ and $\zeta, H$ and its derivatives at $(z,s)$. This is equation (41).
--
--   Equation (41) is the Kolmogorov backward equation that, through the Feynman–Kac representation (Lemma 3), identifies $\mathbb E_{z,t}[R_T]=H(z,t)$ in the proof of Theorem 8.
--
--   **Formalization Note** In Lean, $\zeta$ is the definition `zeta`, written with $-\sigma b\rho_W G_z/G$, which equals $+\sigma b\rho_W H_z/H$. Derivatives are Mathlib's `deriv` in each variable.
-- source:
--   B. Li, Z. Liang, L. Pang, arXiv:2211.14473v2, p. 26, equation (41) (proof of Theorem 8), with ζ from (38), p. 23

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare

/-- (41), p. 26: with `ζ` the coefficient of (38), `H = −1/G` satisfies
`H_t + H_z (a + ρ_W b ζ σ) + ½ b² H_zz + H ζ (μ − r) = 0` on `ℝ × (0, T)`. -/
theorem eq_41 {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G) :
    ∀ z : ℝ, ∀ s ∈ Set.Ioo 0 (M.T : ℝ),
      dt (Hf G) z s + dz (Hf G) z s * (M.a z + M.ρW * M.b z * zeta M G z s * M.σ z)
        + 1 / 2 * M.b z ^ 2 * dzz (Hf G) z s + Hf G z s * zeta M G z s * (M.μ z - M.r) = 0 := by
  sorry

end MonotoneMVJump.Compare
