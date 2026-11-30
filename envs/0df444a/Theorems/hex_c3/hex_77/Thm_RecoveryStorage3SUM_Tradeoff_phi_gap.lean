-- Prove2me | Theorems.hex_c3.hex_77.Thm_RecoveryStorage3SUM_Tradeoff_phi_gap
-- name    : RecoveryStorage3SUM.Tradeoff.phi_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:55:22.36767+00:00
-- url     : https://prove2.me/theorems/c377f5c9-2cb4-5544-ad70-ddfefed85f8e
-- title:
--   Claim 5.1: $\Phi(c)-\widehat\Phi(c)=\sum_{\mathrm{cls}\setminus\mathrm{out}}(a+b-c)^2\ge0$
-- statement:
--   The gap $\Phi(c)-\widehat\Phi(c)$ in the certification check, from the proof of Claim 5.1, Section 5.3, p.15.
--
--   Let $\mathrm{cls}\subseteq\mathbb Z\times\mathbb Z$ be a finite set of pairs (the class of the residue $r$), let $\mathrm{out}\subseteq\mathrm{cls}$ be the output of $\mathrm{Recover}(r)$, and let $c$ be a target. Write
--
--   $$\Phi(c)=\sum_{(a,b)\in\mathrm{cls}}(a+b-c)^2,\qquad\widehat\Phi(c)=\sum_{(a,b)\in\mathrm{out}}(a+b-c)^2.$$
--
--   Then
--
--   1. $\displaystyle \Phi(c)-\widehat\Phi(c)=\sum_{(a,b)\in\mathrm{cls}\setminus\mathrm{out}}(a+b-c)^2$;
--   2. $\widehat\Phi(c)\le\Phi(c)$;
--   3. $\widehat\Phi(c)=\Phi(c)$ if and only if every pair of $\mathrm{cls}$ that is not in $\mathrm{out}$ has sum $a+b=c$.
--
--   These are the first two statements of Claim 5.1. They show that the check $\Phi(c)=\widehat\Phi(c)$ certifies that the output contains every pair of the class whose sum differs from $c$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Claim 5.1 and its proof ('Hence Phi(c) - hatPhi(c) is the sum of (a+b-c)^2 over the pairs of the class of r that are not in out. Every term of this sum is nonnegative. A term is zero if and only if a+b=c'), p.15

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Claim 5.1, p.15: if the output `out` is contained in the class `cls` of `r`, then
`Φ(c) - Φ̂(c)` is the sum of `(a+b-c)^2` over the pairs of the class not in `out`; hence
`Φ̂(c) ≤ Φ(c)`, with equality iff every pair of the class missing from `out` sums to `c`. -/
theorem phi_gap (cls out : Finset (ℤ × ℤ)) (c : ℤ) (h : out ⊆ cls) :
    (∑ x ∈ cls, (x.1 + x.2 - c) ^ 2) - (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) =
        ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 ∧
      (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) ≤ ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 ∧
      ((∑ x ∈ out, (x.1 + x.2 - c) ^ 2) = ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 ↔
        ∀ x ∈ cls, x ∉ out → x.1 + x.2 = c) := by sorry

end RecoveryStorage3SUM.Tradeoff
