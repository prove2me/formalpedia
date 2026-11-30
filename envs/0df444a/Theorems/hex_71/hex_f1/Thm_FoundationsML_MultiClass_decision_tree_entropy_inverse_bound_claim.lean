-- Prove2me | Theorems.hex_71.hex_f1.Thm_FoundationsML_MultiClass_decision_tree_entropy_inverse_bound_claim
-- name    : FoundationsML.MultiClass.decision_tree_entropy_inverse_bound_claim
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:23:07.07783+00:00
-- url     : https://prove2.me/theorems/71f12d27-ba29-5b4b-a402-5cd36a131b6c
-- title:
--   Kearns–Mansour Theorem 9 claim $H^{-1}(y)\ge y/(2\log(2/y))$ (false as printed)
-- statement:
--   This is an inequality asserted in the proof of Theorem 9 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 12, about the binary entropy splitting criterion. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this result. The claim, as printed, is **false**; this entry records it so that it can be refuted.
--
--   **Setting.** The paper's splitting criteria are normalized so that $G(1/2)=1$ (Section 2). Hence the entropy criterion is the base-2 binary entropy
--   $$H(x)=-x\log_2x-(1-x)\log_2(1-x).$$
--   Its inverse $H^{-1}(y)$ is defined as the unique $x\in[0,1/2]$ with $H(x)=y$.
--
--   **Claimed statement (p. 12).** "It can be shown that $H^{-1}(y)\ge y/(2\log(2/y))$ for all $y\in[0,1]$." Substituting $y=H(x)$, this reads: for every $x\in(0,1/2]$,
--   $$\frac{H(x)}{2\log_2\!\big(2/H(x)\big)}\le x.$$
--
--   **Why it fails.** Take $x=1/4$. Then $H(1/4)=2-\tfrac34\log_23\approx0.811$, and
--   $$\frac{H(1/4)}{2\log_2(2/H(1/4))}\approx0.312>0.25.$$
--   The inequality does hold for small $y$, which is the regime that matters asymptotically. So Theorem 9 itself survives, with a different constant: numerically, $H^{-1}(y)\ge y/(2\log_2(4/y))$ holds on $[0,1]$.
--
--   **Formalization Note.** The claim is stated for $x\in(0,1/2]$ through $y=H(x)$, with base-2 logarithms (`Real.logb 2`) in both the entropy and the bound, as the normalization $G(1/2)=1$ requires.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 12, proof of Theorem 9 (sentence after Eq. (42)); normalization G(1/2)=1 from Section 2, p. 2. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6, p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_entropy_inverse_bound_claim (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    (-x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)) /
      (2 * Real.logb 2 (2 / (-x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)))) ≤ x := by sorry

end FoundationsML.MultiClass
