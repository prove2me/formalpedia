-- Prove2me | Theorems.hex_57.hex_d8.Thm_Helfgott_zero_sum_boundG_book
-- name    : Helfgott.zero_sum_boundG_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T11:33:23.077786+00:00
-- url     : https://prove2.me/theorems/57d84ba8-e92e-5142-8d19-cf375841fe2f
-- title:
--   Explicit bound for the sum over zeros inside the critical strip
-- statement:
--   Let $f$ be a polynomial Dirichlet datum with $T$-truncated zeros satisfying $f(u)=0$ and $u=0$ or $0<\Re u<1$, and let $M$ be a Mellin transform whose critical-line values form $F$ with $\int|F|^2\le Q_1$, $\int|F'|^2\le Q_2$ and a geometric tail above $T_0$. Assuming $\Re\rho=1/2$ for zeros with $|\Im\rho|\le T_0$, \[ \Big|\sum_{u\in Z} m_u M(u)x^{u}\Big| \le G_0Z_3(B,0)+\sqrt{x}E_1(B,T_0,Q_1,Q_2)+xE_2(B,\kappa,T_0;E_B,E_A,\rho_B,\rho_A), \] the three terms being the zero at the origin, the critical-line zeros up to height $T_0$, and the geometric tail.
-- source:
--   TernaryGoldbach.Explicit.ZeroSumGen.zero_sum_boundG

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
open Complex MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem zero_sum_boundG_book {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ)
    (hcls : ∀ T : ℝ, ∀ u ∈ zerosRectD f T, f u = 0 ∧ (u = 0 ∨ (0 < u.re ∧ u.re < 1)))
    {T0 : ℝ} (hT0 : 50 ≤ T0)
    (hG : ∀ ρ : ℂ, f ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2)
    (M : ℂ → ℂ) {G0 : ℝ} (hM0 : ‖M 0‖ ≤ G0)
    {F F' : ℝ → ℂ} (hMF : ∀ t : ℝ, M (((1 / 2 : ℝ) : ℂ) + t * I) = F t)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2)
    (hF2 : Integrable fun t => ‖F t‖ ^ 2) (hF2' : Integrable fun t => ‖F' t‖ ^ 2)
    (hFQ : ∫ t, ‖F t‖ ^ 2 ≤ Q1) (hFQ' : ∫ t, ‖F' t‖ ^ 2 ≤ Q2)
    {EB' EA' ρB ρA : ℝ} (hEB : 0 ≤ EB') (hEA : 0 ≤ EA') (hρB0 : 0 ≤ ρB) (hρB1 : ρB < 1)
    (hρA0 : 0 ≤ ρA) (hρA1 : ρA < 1)
    (htail : ∀ s : ℂ, 0 < s.re → s.re < 1 → T0 < |s.im| →
      ‖M s‖ ≤ EB' * ρB ^ ⌊(|s.im| - T0) / 4.4⌋₊ + EA' * ρA ^ ⌊(|s.im| - T0) / 4.4⌋₊)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ‖∑ u ∈ zerosRectD f T, (multRectD f T u : ℂ) * (M u * (x : ℂ) ^ u)‖ ≤
      G0 * Z3g B 0 + √x * E1g B T0 Q1 Q2 + x * E2g B κ T0 EB' EA' ρB ρA  := by sorry

end Helfgott
