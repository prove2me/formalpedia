-- Prove2me | Theorems.hex_b1.hex_98.Thm_TernaryGoldbach_MinorArcs_typeII_641_book
-- name    : TernaryGoldbach.MinorArcs.typeII_641_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T19:57:45.324216+00:00
-- url     : https://prove2.me/theorems/b198a0d5-b1d4-5c93-ab82-bf6a60704346
-- title:
--   Type II analytic core (Helfgott 6.41), general parameters
-- statement:
--   ## Analytic core of the b case: Helfgott's estimate (6.41)
--
--   Assume $2\alpha=a/q+\delta/x+k$, $|\delta/x|\le1/(qQ)$, $8\le|\delta|$, $x\le Q^2$, $q\le\rho Q< Q$, $1\le U$, $2\cdot10^6\le V\le\theta|\delta|q\le x/U$ and $\theta|\delta|q\ge |\delta|q(1+x/(2UQ))e/4$. Put $c=|\delta|q(1+x/(2UQ))/4$. Then the Type II sum is bounded by the explicit expression obtained by applying (5.57) below $\theta|\delta|q$ and (5.56) above it: a totient term involving $\log c$, a $\kappa_1$-weighted term, the main $\sqrt{x^2/(2|\delta|q)+x^2/(16(1-\rho)Q)}$ term, and the non-prime contribution.
--
--   The b book node specialises $\theta=8$, $\rho=(T/6)/Q_2(T)$, $x=T^3$, $U=U_2(T)$, $V=V_2(T)$ and proves the numerical final inequality in the parent. This node isolates the analytic large-sieve input. It assumes the Platt verification and the Ramaré–Möbius bound through `Fact` instances.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/TypeIITotalGen.lean`, theorem `typeII_641` (Helfgott (6.41)).
-- source:
--   calr3/ternary-goldbach, TypeIITotalGen.lean, typeII_641 (Helfgott 6.41)

import Mathlib
import Definitions.hex_1c.hex_ea.Def_TG29c1
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_3d.hex_61.Def_TG2_Circle
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem typeII_641_book {α x δ Q ρ θ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) (hρ1 : ρ < 1) (hqρ : (q : ℝ) ≤ ρ * Q) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hVA : (V : ℝ) ≤ θ * |δ| * q) (hAU : θ * |δ| * q ≤ x / U)
    (hθ : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ θ * |δ| * q) :
    let c := |δ| * q * (1 + x / (2 * U * Q)) / 4
    ‖typeII α x U V‖ ≤
      4 * x * √(2 / |δ| / (2 * Nat.totient q)) * √((Real.log (x / (U * (θ * |δ| * q))) +
        Real.log c * (Real.log (Real.log (x / U / c)) -
          Real.log (Real.log (θ * |δ| * q / c)))) *
        (0.15107 * Real.log (x / (U * (θ * |δ| * q))) + 0.0231 + 2 * zeta3 * √(x / (θ * |δ| * q)) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      4 * (√(kap1 x U V) * (√(x ^ 2 / (2 * |δ| * q) + x ^ 2 / (16 * (1 - ρ) * Q)) * (2 / 3 *
        (Real.log (θ * |δ| * q) * √(Real.log (θ * |δ| * q)) - Real.log V * √(Real.log V))) +
        √(1 / (2 * (1 - ρ))) * x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (θ * |δ| * q)) * √(θ * |δ| * q))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by sorry

end TernaryGoldbach.MinorArcs
