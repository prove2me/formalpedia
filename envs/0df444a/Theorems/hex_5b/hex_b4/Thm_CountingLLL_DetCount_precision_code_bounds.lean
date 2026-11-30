-- Prove2me | Theorems.hex_5b.hex_b4.Thm_CountingLLL_DetCount_precision_code_bounds
-- name    : CountingLLL.DetCount.precision_code_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:55:58.168506+00:00
-- url     : https://prove2.me/theorems/5bb47987-74bf-5c58-9611-f0b17dac620b
-- title:
--   $\varepsilon/2 < 2^{-s(\varepsilon)} \le \varepsilon$ for the precision request
-- statement:
--   For an accuracy parameter $0<\varepsilon<1$, the precision request of the counting algorithm is
--
--   $$
--   s(\varepsilon) = \max\bigl(1, \lceil \log_2(1/\varepsilon)\rceil\bigr),
--   $$
--
--   and it represents the dyadic tolerance $\eta = 2^{-s(\varepsilon)}$. This tolerance is within a factor $2$ of $\varepsilon$:
--
--   $$
--   \frac{\varepsilon}{2} < 2^{-s(\varepsilon)} \le \varepsilon .
--   $$
--
--   In the proof of Theorem 1.2, the right-hand inequality lets the algorithm run with relative accuracy $\eta$ and still meet the target accuracy $\varepsilon$. The left-hand inequality shows that $s(\varepsilon) = O(\log(1/\varepsilon))$, so the truncation budget $L = O(\log(m/\varepsilon))$ and the resulting running time keep their stated form.
--
--   **Formalization Note** $s(\varepsilon)$ is the platform definition `precisionCode`, the precision input written on the tape of the counting program.
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4.2 (Proof of Theorem 1.2): accuracy ε and L = O(log(m/ε)); precision request s(ε) as in the platform definition precisionCode

import Definitions.hex_c6.hex_d7.Def_CountingLLL_DetCount_Machine

set_option autoImplicit false

namespace CountingLLL.DetCount

theorem precision_code_bounds (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ε / 2 < ((1 : ℝ) / 2) ^ precisionCode ε ∧ ((1 : ℝ) / 2) ^ precisionCode ε ≤ ε := by sorry

end CountingLLL.DetCount
