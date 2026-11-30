-- Prove2me | Theorems.hex_65.hex_b0.Thm_RGGThreshold_rbf52_num
-- name    : RGGThreshold.rbf52_num
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:11.363669+00:00
-- url     : https://prove2.me/theorems/65b08f91-9e1b-52da-a861-2660814a98ed
-- title:
--   Numerical inequality collecting the error terms of Lemma 5.2(a)
-- statement:
--   Let $s,q,D,\ell,K,C_4,C_c\ge0$ and $u,\varepsilon,\gamma,\Delta,L_{\rm abs},L_{\rm sum},z$ be real numbers with $s\ge1$, $0<q\le1$, $sq\ge1$, $s^2\le D$, $\ell\ge1$, and
--
--   $$0\le u\le\frac{s^2}{D^2},\quad 0\le\varepsilon\le\frac{10\ell s}{D^2},\quad 0\le\gamma\le\frac{10\ell s}{D},\quad 0\le\Delta\le\frac{8C_c\ell^3}{D^2},$$
--   $$0\le L_{\rm abs}\le 6\ell Kq^2s^2,\quad |L_{\rm sum}|\le 6\ell^2Ksq,\quad 0\le z\le3\ell .$$
--
--   Then
--
--   $$s^2\frac{8194\,C_4\ell^4}{D^2}+\frac u2 z|L_{\rm sum}|+(4u^2+12\varepsilon)\,4\ell\,(L_{\rm abs}+s^2\gamma)+\frac u2(4\ell\gamma s^2+\gamma L_{\rm abs})+2\Delta(L_{\rm abs}+s^2\gamma)$$
--   $$\le 10^4(1+C_4+K+C_c+C_cK)\,\ell^4\Big(\frac{s^3q}{D^2}+\frac{s^5}{D^3}\Big).$$
--
--   With $s=\sqrt n$, $q=\sqrt p$, $D=\sqrt d$ the right-hand side is $O(\ell^4)\big(n^{3/2}p^{1/2}/d+n^{5/2}/d^{3/2}\big)\le O(\ell^4)R_{n,d,p}$. The left-hand side collects the error terms of the proof of Lemma 5.2(a): the $(1+c^4)/k$ terms from Lemma 4.4, the first-order shift $u/2=v/(2d)$ of the rescaling factor multiplied by $\sum_i\lambda_{vi}$, the second-order and projection errors, and the error $\Delta$ of the threshold $\sqrt d\,\tau$ against $z_p$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §5, proof of Lemma 5.2(a), p.16 (summation of the per-edge errors against $R_{n,d,p}$)

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn

namespace RGGThreshold

theorem rbf52_num (s q D ℓ K C₄ Cc u ε γ Δ Labs Lsum z : ℝ)
    (hs : 1 ≤ s) (hq0 : 0 < q) (hq1 : q ≤ 1) (hsq : 1 ≤ s * q) (hD : s ^ 2 ≤ D) (hℓ : 1 ≤ ℓ)
    (hK : 0 ≤ K) (hC₄ : 0 ≤ C₄) (hCc : 0 ≤ Cc)
    (hu0 : 0 ≤ u) (hu : u ≤ s ^ 2 / D ^ 2)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 10 * ℓ * s / D ^ 2)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 10 * ℓ * s / D)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 8 * Cc * ℓ ^ 3 / D ^ 2)
    (hL0 : 0 ≤ Labs) (hL : Labs ≤ 6 * ℓ * K * q ^ 2 * s ^ 2)
    (hLs : |Lsum| ≤ 6 * ℓ * K * s * q * ℓ)
    (hz0 : 0 ≤ z) (hz : z ≤ 3 * ℓ) :
    s ^ 2 * (2 * C₄ * 4097 * ℓ ^ 4 / D ^ 2) + u / 2 * z * |Lsum| +
      ((4 * u ^ 2 + 12 * ε) * (4 * ℓ) * (Labs + s ^ 2 * γ) + u / 2 * (4 * ℓ * γ * s ^ 2 + γ * Labs)) +
      2 * Δ * (Labs + s ^ 2 * γ) ≤
    10000 * (1 + C₄ + K + Cc + Cc * K) * ℓ ^ 4 *
      (s ^ 2 * s * q / D ^ 2 + (s ^ 2) ^ 2 * s / (D ^ 2 * D)) := by sorry

end RGGThreshold
