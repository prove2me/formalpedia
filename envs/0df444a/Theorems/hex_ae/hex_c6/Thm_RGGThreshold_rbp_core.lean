-- Prove2me | Theorems.hex_ae.hex_c6.Thm_RGGThreshold_rbp_core
-- name    : RGGThreshold.rbp_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:19:11.418286+00:00
-- url     : https://prove2.me/theorems/aec6ecbe-e84e-59a2-88cf-94a399770c82
-- title:
--   Deterministic error propagation for the moments in Proposition 6.1
-- statement:
--   Let $\ell_g\ge1$, $1\le n\le d$, $d/2\le m\le d$, $p\ge 1/n$, $D\ge p/2$, $0\le z\le3\ell_g$, $|\lambda|\le z+1$, and let $L,T$ satisfy $|L-\lambda|\le|T-z|\le 1/4$ and $|L-\lambda-\lambda(z-\lambda)(z-T)|\le 10(1+z+|T|)^3(T-z)^2$. Let $u=\sqrt d\,c$ with $|c|\le\varepsilon=10\sqrt{n\ell_g}/d$, $|T-(z-u)|\le K_1\ell_g^3n/d$, and let $P,I_1,I_2,I_4$ be numbers with
--   $$|P-D|\le \tfrac{C_h}{m}\le\tfrac D2,\quad \Big|I_1-\tfrac{DL}{\sqrt m}\Big|\le\tfrac{C_h}{m\sqrt m},\quad \Big|I_2-\tfrac{D(1+TL)}{m}\Big|\le\tfrac{C_h}{m^2},\quad \Big|I_4-\tfrac{D(3+(T^3+3T)L)}{m^2}\Big|\le\tfrac{C_h}{m^3}.$$
--   Let $0\le\rho\le1$ with $|\rho/\sqrt m-1/\sqrt d|\le 4\varepsilon/\sqrt d$, $|\rho^2/m-1/d|\le2\varepsilon/d$, $0\le\tau_b\le 2d^{-20}$, and $|J_1-\rho I_1|,|J_2-\rho^2I_2|\le\tau_b$, $J_4\le I_4$. Then with $K=2\cdot10^6(1+C_h+K_1+K_1^2)$,
--   $$\Big|\frac{J_1}{P}-\frac{\lambda}{\sqrt d}-\lambda(z-\lambda)c\Big|\le\frac{K\ell_g^9n}{d^{3/2}},\quad\Big|\frac{J_2}{P}-\frac{1+z\lambda}{d}\Big|\le\frac{K\ell_g^9\sqrt n}{d^{3/2}},\quad \frac{J_4}{P}\le\frac{K\ell_g^9}{d^2}.$$
--
--   This is the deterministic bookkeeping step in the proof of Proposition 6.1 of the source: $P,I_k,J_k$ are the mass, the half-line moments and the truncated moments of a conditioned sphere marginal, $D,L,T$ the corresponding Gaussian quantities ($D$ the Gaussian tail mass, $L$ the Mills ratio $\pm\lambda(\mp T)$), and the second-order Taylor expansion of the Mills ratio yields the stated mean and variance.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemma 4.6 and proof of Proposition 6.1, pp.13–22

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB

open MeasureTheory

namespace RGGThreshold

theorem rbp_core (lg n d m p z ℓ L T u c sd sm sn ρ ε K₁ Ch D P I1 I2 I4 J1 J2 J4 τb : ℝ)
    (hlg : 1 ≤ lg) (hn : 1 ≤ n) (hnd : n ≤ d)
    (hsd : sd = Real.sqrt d) (hsm : sm = Real.sqrt m) (hsn : sn = Real.sqrt n)
    (hm : d / 2 ≤ m) (hmd : m ≤ d) (hp : 1 / n ≤ p) (hD : p / 2 ≤ D)
    (hz0 : 0 ≤ z) (hz : z ≤ 3 * lg) (hℓ : |ℓ| ≤ z + 1)
    (hLℓ : |L - ℓ| ≤ |T - z|) (hLT : |L - ℓ - ℓ * (z - ℓ) * (z - T)| ≤ 10 * (1 + z + |T|) ^ 3 * (T - z) ^ 2)
    (hu : u = sd * c) (hc : |c| ≤ ε) (hε : ε = 10 * Real.sqrt (n * lg) / d)
    (hTu : |T - (z - u)| ≤ K₁ * lg ^ 3 * n / d) (hK₁ : 0 ≤ K₁) (hδ : |T - z| ≤ 1 / 4)
    (hCh : 0 ≤ Ch) (he : Ch / m ≤ D / 2) (hPD : |P - D| ≤ Ch / m)
    (hI1 : |I1 - D * L / sm| ≤ Ch / m / sm) (hI2 : |I2 - D * (1 + T * L) / m| ≤ Ch / m / m)
    (hI4 : |I4 - D * (3 + (T ^ 3 + 3 * T) * L) / m ^ 2| ≤ Ch / m / m ^ 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρm : |ρ / sm - 1 / sd| ≤ 4 * ε / sd)
    (hρ2 : |ρ ^ 2 / m - 1 / d| ≤ 2 * ε / d)
    (hτb0 : 0 ≤ τb) (hτb : τb ≤ 2 / d ^ 20)
    (hJ1 : |J1 - ρ * I1| ≤ τb) (hJ2 : |J2 - ρ ^ 2 * I2| ≤ τb) (hJ4 : J4 ≤ I4) :
    |J1 / P - (ℓ / sd + ℓ * (z - ℓ) * c)| ≤
        2000000 * (1 + Ch + K₁ + K₁ ^ 2) * lg ^ 9 * n / (d * sd) ∧
    |J2 / P - (1 + z * ℓ) / d| ≤ 2000000 * (1 + Ch + K₁ + K₁ ^ 2) * lg ^ 9 * sn / (d * sd) ∧
    J4 / P ≤ 2000000 * (1 + Ch + K₁ + K₁ ^ 2) * lg ^ 9 / d ^ 2 := by sorry

end RGGThreshold
