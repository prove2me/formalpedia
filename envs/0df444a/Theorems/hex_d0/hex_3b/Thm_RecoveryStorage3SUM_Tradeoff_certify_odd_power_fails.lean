-- Prove2me | Theorems.hex_d0.hex_3b.Thm_RecoveryStorage3SUM_Tradeoff_certify_odd_power_fails
-- name    : RecoveryStorage3SUM.Tradeoff.certify_odd_power_fails
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:11:46.917155+00:00
-- url     : https://prove2.me/theorems/d03bb1da-c2fb-5773-97cd-c6502d857555
-- title:
--   Claim 5.1 sharpness: an odd-power check $\sum(a+b-c)^e$ does not certify
-- statement:
--   The square in the certification check of Claim 5.1 (p.15) cannot be replaced by an odd power.
--
--   Claim 5.1 certifies a run for a target $c$ by testing $\Phi(c)=\widehat\Phi(c)$, where
--   $$\Phi(c)=\sum_{(a,b)\in\text{class of }r}(a+b-c)^2,\qquad \widehat\Phi(c)=\sum_{(a,b)\in\mathrm{out}}(a+b-c)^2.$$
--   It concludes that $\mathrm{out}$ contains every pair of the class whose sum differs from $c$.
--
--   For every odd exponent $e$, the analogous statement is false: there are finite sets $O\subseteq P\subseteq\mathbb Z^2$ and $c\in\mathbb Z$ with
--
--   $$\sum_{(a,b)\in P}(a+b-c)^e=\sum_{(a,b)\in O}(a+b-c)^e,$$
--
--   yet some pair $(a,b)\in P\setminus O$ has $a+b\neq c$. With an odd exponent, deviations of opposite signs cancel; the even exponent makes every term nonnegative and zero exactly when $a+b=c$, which is what Claim 5.1 uses.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, The check and Claim 5.1 (Φ(c) = Σ_{class}(a+b-c)^2, certified iff Φ(c) = Φ̂(c)), pp.14-15; necessity of an even weight

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Sharpness of the squared weight in the certification check (Claim 5.1, p.15): for every odd
exponent `e`, the check `∑_{class} (a + b - c)^e = ∑_{out} (a + b - c)^e` does NOT guarantee that
`out` contains every pair of the class whose sum differs from `c`. -/
theorem certify_odd_power_fails (e : ℕ) (he : Odd e) :
    ¬ ∀ (P O : Finset (ℤ × ℤ)) (c : ℤ), O ⊆ P →
      ∑ x ∈ P, (x.1 + x.2 - c) ^ e = ∑ x ∈ O, (x.1 + x.2 - c) ^ e →
      ∀ x ∈ P, x ∉ O → x.1 + x.2 = c := by sorry

end RecoveryStorage3SUM.Tradeoff
