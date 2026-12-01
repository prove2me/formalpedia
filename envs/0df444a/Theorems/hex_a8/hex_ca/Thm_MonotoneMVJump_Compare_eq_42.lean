-- Prove2me | Theorems.hex_a8.hex_ca.Thm_MonotoneMVJump_Compare_eq_42
-- name    : MonotoneMVJump.Compare.eq_42
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:36:08.336186+00:00
-- url     : https://prove2.me/theorems/a8caf46d-1840-5923-aa42-1c97a85a7040
-- title:
--   (42), p. 26 — $H$ solves the Feynman–Kac equation for $\mathbb E[R_T^2]$
-- statement:
--   Let $G=-e^{F}$ solve (20) in the bounded class of the paper, let $H=-1/G$, and let $\zeta$ be the coefficient of (38). Under the standing assumptions of the market ($\rho_W^2+\bar\rho_W^2=1$, $\Sigma>0$), for every $z\in\mathbb R$ and $s\in(0,T)$,
--   $$H_t+H_z\big(a+2\rho_W b\,\zeta\,\sigma\big)+\tfrac12 H_{zz}b^2+H\Big(\frac{\sigma^2b^2\rho_W^2}{\Sigma}\,\frac{H_z^2}{H^2}-\lambda\Big)=0,$$
--   with the coefficients evaluated at $z$ and $\zeta,H$ and its derivatives at $(z,s)$. This is equation (42).
--
--   Equation (42) is the backward equation that, through the Feynman–Kac representation (Lemma 3), identifies $\mathbb E_{z,t}[R_T^2]=H(z,t)$ in the proof of Theorem 8.
--
--   **Formalization Note** Derivatives are Mathlib's `deriv` in each variable; $\zeta$ is the definition `zeta`.
-- source:
--   B. Li, Z. Liang, L. Pang, arXiv:2211.14473v2, p. 26, equation (42) (proof of Theorem 8)

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare

/-- (42), p. 26: `H = −1/G` satisfies
`H_t + H_z (a + 2ρ_W b ζ σ) + ½ H_zz b² + H (σ² b² ρ_W²/Σ · H_z²/H² − λ) = 0` on `ℝ × (0, T)`. -/
theorem eq_42 {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G) :
    ∀ z : ℝ, ∀ s ∈ Set.Ioo 0 (M.T : ℝ),
      dt (Hf G) z s + dz (Hf G) z s * (M.a z + 2 * M.ρW * M.b z * zeta M G z s * M.σ z)
        + 1 / 2 * dzz (Hf G) z s * M.b z ^ 2
        + Hf G z s * (M.σ z ^ 2 * M.b z ^ 2 * M.ρW ^ 2 / M.Sig z
            * (dz (Hf G) z s ^ 2 / Hf G z s ^ 2) - M.lam z) = 0 := by
  sorry

end MonotoneMVJump.Compare
