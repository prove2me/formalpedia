-- Prove2me | Theorems.hex_b5.hex_ce.Thm_NatInvMeasMWU_claim_5_3_2_covering
-- name    : NatInvMeasMWU.claim_5_3_2_covering
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:53:30.31977+00:00
-- url     : https://prove2.me/theorems/b5ce89a6-55bc-53ef-bebf-ea8a933d672a
-- title:
--   Claim 5.3.2: every interval in the core eventually covers the core
-- statement:
--   Let $F(y) = y + b - \dfrac{1}{e^{-ay}+1}$ with $27.5 \le a \le 40$, $1/4 \le b \le 1/2$, critical points $y_l < y_r$ and fixed point $y_f$, and assume the Misiurewicz coincidences $F^2(y_r) = y_l$ and $F^3(y_l) = y_f$. Let $K = [F(y_r), F(y_l)]$ be the core interval and $\lambda$ Lebesgue measure.
--
--   Then $F$ is locally eventually onto on $K$: for every non-degenerate interval $[u,v]\subseteq K$ there is $k\ge 0$ with
--
--   $$
--   K \subseteq F^k([u,v]).
--   $$
--
--   This is the covering property used to propagate full Lebesgue density from one interval to the whole core in the proof of ergodicity. It follows from the absence of homtervals and from the combinatorics of the postcritical orbit $F(y_r)\mapsto y_l\mapsto F(y_l)\mapsto F^2(y_l)\mapsto y_f$, where $y_f$ is an orientation-reversing repelling fixed point.
-- source:
--   M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHÉS 53 (1981), Section 6 (ergodicity), covering argument; Section 4 Theorem (4.6); applied to the conjugate MWU map F of arXiv:2607.21805v1, eq. (12) p. 9, Claim 5.3.2 pp. 14-15

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace NatInvMeasMWU

theorem claim_5_3_2_covering (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ u v : ℝ, Fconj a b (yr a) ≤ u → u < v → v ≤ Fconj a b (yl a) →
      ∃ k : ℕ, Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ⊆ (Fconj a b)^[k] '' Icc u v := by
  sorry

end NatInvMeasMWU
