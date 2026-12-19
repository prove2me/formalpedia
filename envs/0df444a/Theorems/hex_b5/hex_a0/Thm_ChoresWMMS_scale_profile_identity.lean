-- Prove2me | Theorems.hex_b5.hex_a0.Thm_ChoresWMMS_scale_profile_identity
-- name    : ChoresWMMS.scale_profile_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:29:10.650994+00:00
-- url     : https://prove2.me/theorems/b5a0b0c9-0e26-5710-bead-26fce2e4e9fb
-- title:
--   $F_s(t)-F_\rho(t)=-\int_\rho^s N_q(t)\,dq/q$ (equation (15))
-- statement:
--   Pointwise form of the scale-change identity (proof of Lemma 4.7, equation (15)).
--
--   Let $M$ be a finite set of chores with prices $p_h\in\mathbb R$, and define the upper-tail functions
--   $$
--   D(z)=|\{h:p_h>z\}|,\qquad E(z)=\sum_h (p_h-z)^+ .
--   $$
--   Fix $a\ge0$ (in the source $a=t\,\omega(t)$ for a fixed $t>0$) and scales $\rho,s>0$. Then
--   $$
--   E(sa)-E(\rho a)=-\int_\rho^s \frac{q\,a\,D(qa)}{q}\,dq ,
--   $$
--   with the usual orientation when $s<\rho$.
--
--   With $a=t\omega(t)$, the left side is $F_s(t)-F_\rho(t)$ and the integrand is $N_q(t)/q$, where $F_q(t)=E(qt\omega(t))$ and $N_q(t)=qt\omega(t)D(qt\omega(t))$ are the profiles of (11). Integrating this identity against $dt/t$ and interchanging the two integrals gives equation (15), $\int_0^\infty(F_s(t)-F_\rho(t))\,\frac{dt}{t}=-\int_\rho^s J(q)\,\frac{dq}{q}$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.7, eq. (15), p. 9: 'Furthermore, E(x) − E(y) = ∫_x^y D(z) dz implies ∫_0^∞ (F_s(t) − F_ρ(t)) dt/t = −∫_ρ^s J(q) dq/q. (15) Use z = qtω(t) and interchange the compact scale integral with the t-integral.' Definitions (11), p. 8.

import Mathlib

namespace ChoresWMMS

open Finset MeasureTheory

theorem scale_profile_identity {H : Type} [Fintype H] (p : H → ℝ) (a ρ s : ℝ) (ha : 0 ≤ a)
    (hρ : 0 < ρ) (hs : 0 < s) :
    (∑ h, max (p h - s * a) 0) - (∑ h, max (p h - ρ * a) 0) =
      -∫ q in ρ..s, (q * a * ((univ.filter (fun h => q * a < p h)).card : ℝ)) / q := by sorry

end ChoresWMMS
