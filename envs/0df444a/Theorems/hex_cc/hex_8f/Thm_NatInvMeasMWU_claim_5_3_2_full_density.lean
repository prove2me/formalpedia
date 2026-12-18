-- Prove2me | Theorems.hex_cc.hex_8f.Thm_NatInvMeasMWU_claim_5_3_2_full_density
-- name    : NatInvMeasMWU.claim_5_3_2_full_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:53:30.823906+00:00
-- url     : https://prove2.me/theorems/cc8f7101-c9c2-5b9d-a4e6-3cc6ce8e512a
-- title:
--   Claim 5.3.2: an invariant set of positive measure has full measure on some interval of the core
-- statement:
--   Let $F(y) = y + b - \dfrac{1}{e^{-ay}+1}$ with $27.5 \le a \le 40$, $1/4 \le b \le 1/2$, critical points $y_l < y_r$ and fixed point $y_f$, and assume the Misiurewicz coincidences $F^2(y_r) = y_l$ and $F^3(y_l) = y_f$. Let $K = [F(y_r), F(y_l)]$ be the core interval and $\lambda$ Lebesgue measure.
--
--   Then every completely invariant measurable set $A\subseteq\mathbb R$ ($F^{-1}(A)=A$) with $\lambda(K\cap A)>0$ has full measure on some non-degenerate interval of the core: there are $u<v$ with $[u,v]\subseteq K$ and
--
--   $$
--   \lambda([u,v]\setminus A)=0 .
--   $$
--
--   This is the analytic half of the ergodicity proof. One takes a Lebesgue density point $x$ of $A$ whose orbit returns infinitely often to a fixed distance from the finite postcritical set $P=\{F(y_r),y_l,F(y_l),F^2(y_l),y_f\}$. Koebe's distortion lemma for maps with negative Schwarzian derivative then transports the density of $A$ near $x$ to balls of fixed radius around the return points $F^n(x)$, and a limit point of the returns gives the interval.
-- source:
--   M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHÉS 53 (1981), Section 6, proof of ergodicity (density point and Koebe distortion argument, Lemma (4.3)); applied to the conjugate MWU map F of arXiv:2607.21805v1, eq. (12) p. 9, Claim 5.3.2 pp. 14-15

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace NatInvMeasMWU

theorem claim_5_3_2_full_density (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ A : Set ℝ, MeasurableSet A → Fconj a b ⁻¹' A = A →
      volume (Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ A) ≠ 0 →
      ∃ u v : ℝ, Fconj a b (yr a) ≤ u ∧ u < v ∧ v ≤ Fconj a b (yl a) ∧
        volume (Icc u v \ A) = 0 := by
  sorry

end NatInvMeasMWU
