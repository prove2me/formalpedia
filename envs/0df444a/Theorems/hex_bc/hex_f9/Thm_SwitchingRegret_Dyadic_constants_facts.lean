-- Prove2me | Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts
-- name    : SwitchingRegret.Dyadic.constants_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:36.7159+00:00
-- url     : https://prove2.me/theorems/bcf99b51-ba44-4fe7-b7de-8d8947c2cfd0
-- title:
--   Numerical facts about $L=\lceil 8\log T\rceil$ and the learning rates $\eta_j$
-- statement:
--   Let $2\le K<T$, $L=\lceil 8\log T\rceil$ and $\eta_j=2^{j-1}L/\sqrt{KT}$. Then:
--
--   1. $\log T>1$, $8\log T\le L<8\log T+1$ and $L\ge 9$;
--   2. $2(\lfloor\log_2T\rfloor+1)\le 5\log T$;
--   3. $\eta_j>0$ for all $j$, $\eta_1\le\eta_j$ for $j\ge1$, and $\eta_{j+1}=2\eta_j$ for $j\ge1$;
--   4. $KT\eta_1=L\sqrt{KT}$;
--   5. $\log\bigl(6K^2T^4(T+1)\bigr)\le L$.
--
--   These are the parameter inequalities used repeatedly in the proof of Theorem 3.1 (dyadic cover size, the arm-penalty bound in the proof of Lemma 4.5, and the rate lower bound).
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Algorithm 1 parameters (PDF p.6-7), and the numerical steps in Appendix A.3 and A.5 (PDF pp.20, 23-24)

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem constants_facts {K T : ℕ} (hK : 2 ≤ K) (hT : K < T) :
    1 < Real.log T ∧ 8 * Real.log T ≤ (L T : ℝ) ∧ (L T : ℝ) < 8 * Real.log T + 1 ∧ 9 ≤ L T ∧
      2 * ((Nat.log 2 T : ℝ) + 1) ≤ 5 * Real.log T ∧
      (∀ j, 0 < eta K T j) ∧ (∀ j, 1 ≤ j → eta K T 1 ≤ eta K T j) ∧
      (∀ j, 1 ≤ j → eta K T (j + 1) = 2 * eta K T j) ∧
      (K : ℝ) * T * eta K T 1 = (L T : ℝ) * Real.sqrt ((K : ℝ) * T) ∧
      Real.log (6 * (K : ℝ) ^ 2 * (T : ℝ) ^ 4 * (T + 1)) ≤ (L T : ℝ) := by sorry

end SwitchingRegret.Dyadic
