-- Prove2me | Theorems.hex_93.hex_73.Thm_NatInvMeasMWU_claim_5_3_2_local_inverse
-- name    : NatInvMeasMWU.claim_5_3_2_local_inverse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:00:45.686534+00:00
-- url     : https://prove2.me/theorems/9373672a-6068-54ef-8449-4bb464f7f7ec
-- title:
--   Claim 5.3.2: local inverse estimates near the postcritical points
-- statement:
--   Let $F(y) = y + b - \dfrac{1}{e^{-ay}+1}$ with $27.5 \le a \le 40$, $1/4 \le b \le 1/2$, critical points $y_l < y_r$ and fixed point $y_f$, and assume $F^2(y_r) = y_l$ and $F^3(y_l) = y_f$. Let $K = [p_0, p_5]$ with $p_0 = F(y_r)$, $p_5 = F(y_l)$, and $p_1 = F(p_5)$. Write $B(p, s)$ for the open interval $(p - s, p + s)$.
--
--   Then preimages in $K$ of small neighbourhoods of the postcritical points are controlled as follows. There are $s_0 > 0$, $C > 0$ and two points $z_1, z_2 \in (y_l, y_r)$ different from $y_f$ (the preimages of $y_l$ and of $p_1$ on the decreasing branch) such that for all $0 < s \le s_0$:
--
--   1. $K \cap F^{-1}B(p_0, s) \subseteq B(y_r, C\sqrt s)$;
--   2. $K \cap F^{-1}B(y_l, s) \subseteq B(p_0, Cs) \cup B(z_1, Cs)$;
--   3. $K \cap F^{-1}B(p_5, s) \subseteq B(y_l, C\sqrt s)$;
--   4. $K \cap F^{-1}B(p_1, s) \subseteq B(p_5, Cs) \cup B(z_2, Cs)$;
--   5. $K \cap F^{-1}B(y_f, s) \subseteq B(y_f, s/2) \cup B(p_1, Cs)$.
--
--   Items 1 and 3 express that the critical points $y_r$, $y_l$ are non-degenerate (quadratic), items 2 and 4 that the remaining preimages are regular, and item 5 that the fixed point $y_f$ is repelling with $|F'(y_f)| > 2$ (its other preimage is $p_1$, since $F(p_1) = y_f$). These are the local estimates behind Misiurewicz's Lemmas (3.4)–(3.7): they let one transport smallness of measure along the finite postcritical orbit $y_r \mapsto p_0 \mapsto y_l \mapsto p_5 \mapsto p_1 \mapsto y_f$.
-- source:
--   M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHÉS 53 (1981), Lemmas (3.4)-(3.7), pp. 21-29 (local behaviour near critical and postcritical points); applied to the conjugate MWU map F of arXiv:2607.21805v1, eq. (12) p. 9, Claim 5.3.2 pp. 14-15

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace NatInvMeasMWU

theorem claim_5_3_2_local_inverse (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∃ s₀ C z₁ z₂ : ℝ, 0 < s₀ ∧ 0 < C ∧ yl a < z₁ ∧ z₁ < yr a ∧ z₁ ≠ yf a b ∧
      yl a < z₂ ∧ z₂ < yr a ∧ z₂ ≠ yf a b ∧
      ∀ s : ℝ, 0 < s → s ≤ s₀ →
        Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ Fconj a b ⁻¹' ball (Fconj a b (yr a)) s ⊆
            ball (yr a) (C * √s) ∧
        Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ Fconj a b ⁻¹' ball (yl a) s ⊆
            ball (Fconj a b (yr a)) (C * s) ∪ ball z₁ (C * s) ∧
        Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ Fconj a b ⁻¹' ball (Fconj a b (yl a)) s ⊆
            ball (yl a) (C * √s) ∧
        Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩
            Fconj a b ⁻¹' ball (Fconj a b (Fconj a b (yl a))) s ⊆
            ball (Fconj a b (yl a)) (C * s) ∪ ball z₂ (C * s) ∧
        Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ Fconj a b ⁻¹' ball (yf a b) s ⊆
            ball (yf a b) (s / 2) ∪ ball (Fconj a b (Fconj a b (yl a))) (C * s) := by
  sorry

end NatInvMeasMWU
