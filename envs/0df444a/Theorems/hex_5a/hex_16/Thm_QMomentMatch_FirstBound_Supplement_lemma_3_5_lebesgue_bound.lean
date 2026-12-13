-- Prove2me | Theorems.hex_5a.hex_16.Thm_QMomentMatch_FirstBound_Supplement_lemma_3_5_lebesgue_bound
-- name    : QMomentMatch.FirstBound.Supplement.lemma_3_5_lebesgue_bound
-- status  : Proved
-- author  : @もち
-- created : 2026-12-12T22:53:22.412636+00:00
-- url     : https://prove2.me/theorems/5a16c41c-085f-55eb-a629-9717805aeb06
-- title:
--   Lebesgue function bound $\sum_i|L_i(t)|\le 4^{A-1}$ for integer nodes in $\{0,\dots,A\}$ at integer points
-- statement:
--   Let $A\ge 2$, $0\le d\le A$ and let $s_0<\dots<s_d$ be integers in $\{0,1,\dots,A\}$. With the Lagrange basis polynomials $L_i(x)=\prod_{h\ne i}\frac{x-s_h}{s_i-s_h}$, for every integer $t\in\{0,\dots,A\}$ we have $$\sum_{i=0}^d |L_i(t)|\le 4^{A-1}.$$ This is the Lebesgue-function bound of Lemma 3.5 (second part), isolated as a separate lemma.
-- source:
--   Kayal, Magniez, Sen, Szabo, STOC 2027 submission #564, Lemma 3.5 (second part), p. 17 (proof: Appendix A, p. 44)

import Mathlib

namespace QMomentMatch.FirstBound.Supplement

theorem lemma_3_5_lebesgue_bound (A d : ℕ) (hA : 2 ≤ A) (hd : d ≤ A) (s : Fin (d + 1) → ℕ)
    (hs : StrictMono s) (hsA : ∀ i, s i ≤ A) :
    ∀ t : ℕ, t ≤ A →
      ∑ i, |∏ h ∈ Finset.univ.erase i, ((t : ℝ) - (s h : ℝ)) / ((s i : ℝ) - (s h : ℝ))| ≤
        (4 : ℝ) ^ (A - 1) := by sorry

end QMomentMatch.FirstBound.Supplement
