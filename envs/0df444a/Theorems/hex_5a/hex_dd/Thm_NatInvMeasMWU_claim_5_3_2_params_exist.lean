-- Prove2me | Theorems.hex_5a.hex_dd.Thm_NatInvMeasMWU_claim_5_3_2_params_exist
-- name    : NatInvMeasMWU.claim_5_3_2_params_exist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:28:11.255212+00:00
-- url     : https://prove2.me/theorems/5addf263-0123-5c50-8716-d25c7b6a33a1
-- title:
--   Section 5.3.2 — parameters with $F^2(y_r)=y_l$ and $F^3(y_l)=y_f$ exist in $[27.5,40]\times[0.25,0.5]$
-- statement:
--   Let $F_{a,b}(y)=y+b-\dfrac{1}{e^{-ay}+1}$ be the map on $\mathbb R$ conjugate to the MWU map $f_{MW}(x)=\dfrac{x}{x+(1-x)e^{a(x-b)}}$ on $(0,1)$ via $y=\frac1a\ln\frac{x}{1-x}$. For $a>4$ write $c_{l,r}=\frac12\mp\sqrt{\frac14-\frac1a}$ for the critical points of $f_{MW}$, and let $y_l,y_r$ be their images and $y_f=\frac1a\ln\frac{b}{1-b}$ the image of the interior fixed point $b$.
--
--   There exist parameters $(a,b)$ with $27.5\le a\le 40$ and $\tfrac14\le b\le\tfrac12$ such that
--
--   $$F_{a,b}^2(y_r)=y_l\qquad\text{and}\qquad F_{a,b}^3(y_l)=y_f .$$
--
--   That is, the second image of the right critical point is the left critical point, and the third image of the left critical point is the fixed point. Numerically, $a\approx 31.04703$ and $b\approx 0.374869$.
--
--   This is the existence half of the Section 5.3.2 claim (case 1.b.i). It provides a parameter pair at which both critical orbits are eventually fixed at the repelling fixed point $y_f$ (a Misiurewicz-type configuration).
-- source:
--   Bielawski, Chotibut, Falniowski, Misiurewicz, Piliouras, Natural Invariant Measures for Chaotic Game Dynamics: Finding Order in Chaos, arXiv:2607.21805v1, Section 5.3.2, pp. 11-13 (PDF 12-14), Figures 2-3 and the argument before Lemma 5.6

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory

namespace NatInvMeasMWU

theorem claim_5_3_2_params_exist :
    ∃ a b : ℝ, 55 / 2 ≤ a ∧ a ≤ 40 ∧ 1 / 4 ≤ b ∧ b ≤ 1 / 2 ∧
      (Fconj a b)^[2] (yr a) = yl a ∧ (Fconj a b)^[3] (yl a) = yf a b := by sorry

end NatInvMeasMWU
