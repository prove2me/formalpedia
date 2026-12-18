-- Prove2me | Theorems.hex_d5.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_core_facts
-- name    : NatInvMeasMWU.claim_5_3_2_core_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:26.597049+00:00
-- url     : https://prove2.me/theorems/d5becf3e-7f81-56fe-bcdb-2874825da036
-- title:
--   Claim 5.3.2: ordering of the postcritical points and invariance of the core interval
-- statement:
--   Let $F(y) = y + b - \dfrac{1}{e^{-ay}+1}$ be the conjugate of the MWU map, with $27.5 \le a \le 40$ and $1/4 \le b \le 1/2$, critical points $y_l < y_r$ (the zeros of $F'$) and fixed point $y_f = \frac1a\ln\frac{b}{1-b}$. Write
--
--   $$
--   p_0 = F(y_r), \qquad p_5 = F(y_l), \qquad p_1 = F(p_5) = F^2(y_l)
--   $$
--
--   for the critical values and the second image of $y_l$. Assume the first Misiurewicz coincidence $F^2(y_r) = y_l$, i.e. $F(p_0) = y_l$. Then:
--
--   1. $y_l = -y_r$ and $y_r > 0$;
--   2. the points are ordered as $p_0 < p_1 < y_l < y_f \le 0 < y_r < p_5$, and $F(y_f) = y_f$;
--   3. $F$ is strictly increasing on $(-\infty, y_l]$, strictly decreasing on $[y_l, y_r]$ and strictly increasing on $[y_r, \infty)$;
--   4. the core interval $K = [p_0, p_5]$ is mapped into itself: $F(K) \subseteq K$.
--
--   These are the basic combinatorial facts behind Claim 5.3.2: they show that $K$ is a trapping interval on which $F$ is bimodal, with the finite postcritical orbit $y_r \mapsto p_0 \mapsto y_l \mapsto p_5 \mapsto p_1$ (which, under the second coincidence $F(p_1) = y_f$, ends at the repelling fixed point).
-- source:
--   arXiv:2607.21805v1, Section 5.3, Claim 5.3.2 and Figure 3 (pp. 13-15): the conjugate map F (eq. (12), p. 9), its critical points y_l, y_r and fixed point y_f; the ordering is the configuration used in the proof of Claim 5.3.2

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace NatInvMeasMWU

theorem claim_5_3_2_core_facts (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a) :
    yl a = - yr a ∧ 0 < yr a ∧
    Fconj a b (yr a) < Fconj a b (Fconj a b (yl a)) ∧
    Fconj a b (Fconj a b (yl a)) < yl a ∧ yl a < yf a b ∧ yf a b ≤ 0 ∧
    yr a < Fconj a b (yl a) ∧ Fconj a b (yf a b) = yf a b ∧
    StrictMonoOn (Fconj a b) (Iic (yl a)) ∧ StrictAntiOn (Fconj a b) (Icc (yl a) (yr a)) ∧
    StrictMonoOn (Fconj a b) (Ici (yr a)) ∧
    MapsTo (Fconj a b) (Icc (Fconj a b (yr a)) (Fconj a b (yl a)))
      (Icc (Fconj a b (yr a)) (Fconj a b (yl a))) := by sorry

end NatInvMeasMWU
