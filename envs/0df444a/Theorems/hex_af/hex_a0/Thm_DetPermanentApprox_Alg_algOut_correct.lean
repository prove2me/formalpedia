-- Prove2me | Theorems.hex_af.hex_a0.Thm_DetPermanentApprox_Alg_algOut_correct
-- name    : DetPermanentApprox.Alg.algOut_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:52:20.507851+00:00
-- url     : https://prove2.me/theorems/afa03ea0-bc0c-43fa-b9e5-204a8daa34c5
-- title:
--   Accuracy of the full permanent approximation algorithm
-- statement:
--   Let $0<\varepsilon\le1$ and let $s=s(\varepsilon)$ be the least integer $s\ge2$ with $2^{-s}\le\varepsilon/4$. For every $n\times n$ matrix $A$ with nonnegative real entries, the output $Q$ of the full algorithm `algOut s A` (phase A scaling and rounding, phase B surrogate minimization, unscaling; with $Q=1$ for $n=0$ and $Q=A_{11}$ for $n=1$) satisfies
--   $$\operatorname{per}A\;\le\;Q\;\le\;(1+\varepsilon)^n\operatorname{per}A.$$
--
--   This is the accuracy half of Theorem 1.1; the running-time and bit-length half concerns the implementation of the same algorithm on the real RAM.
-- source:
--   Dong–Jain, STOC 2027 #704, Theorem 1.1 (accuracy guarantee) and Section 4 (proof of Theorem 1.1: combination of Lemma 4.1 and Lemma 4.3)

import Mathlib
import Definitions.hex_3a.hex_1f.Def_DetPermanentApprox_Alg_Main
open DetPermanentApprox.Main

namespace DetPermanentApprox.Alg
theorem algOut_correct {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    A.permanent ≤ algOut (sOf ε) A ∧ algOut (sOf ε) A ≤ (1 + ε) ^ n * A.permanent := by sorry
end DetPermanentApprox.Alg
