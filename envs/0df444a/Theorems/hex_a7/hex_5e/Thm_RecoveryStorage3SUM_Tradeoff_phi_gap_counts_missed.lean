-- Prove2me | Theorems.hex_a7.hex_5e.Thm_RecoveryStorage3SUM_Tradeoff_phi_gap_counts_missed
-- name    : RecoveryStorage3SUM.Tradeoff.phi_gap_counts_missed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:58:38.36739+00:00
-- url     : https://prove2.me/theorems/a75e8e99-2975-5fb5-8290-98278f13e28d
-- title:
--   Claim 5.1, quantitative: $\Phi(c)-\widehat\Phi(c)\ge\#\{\text{missed pairs with sum}\ne c\}$
-- statement:
--   The certification gap counts the missed pairs. This is a quantitative strengthening of Claim 5.1 (p.15).
--
--   Fix a run and a target $c$, let $r=c\bmod p$, let $\mathrm{cls}$ be the class of $r$ (all pairs $(a,b)\in A\times B$ with $a+b\equiv_pr$), and let $\mathrm{out}\subseteq\mathrm{cls}$ be the output of $\mathrm{Recover}(r)$. With
--   $$\Phi(c)=\sum_{(a,b)\in\mathrm{cls}}(a+b-c)^2,\qquad\widehat\Phi(c)=\sum_{(a,b)\in\mathrm{out}}(a+b-c)^2,$$
--   we have
--
--   $$\Phi(c)-\widehat\Phi(c)\ \ge\ \bigl|\{(a,b)\in\mathrm{cls}\setminus\mathrm{out}:\ a+b\ne c\}\bigr| .$$
--
--   Claim 5.1 states that $\Phi(c)\ge\widehat\Phi(c)$, with equality if and only if $\mathrm{out}$ contains every pair of the class whose sum differs from $c$. The present statement quantifies this. The gap, an integer that the query procedure computes anyway, is an upper bound on the number of such pairs that the run failed to recover. In particular, a gap of $0$ certifies completeness, and any small positive gap bounds how far the value $z_j(c)$ can be from $\mathrm{count}_{A'\times B'}(c)$ in a clean run.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Claim 5.1 and its proof ('Phi(c) - Phi^(c) is the sum of (a+b-c)^2 over the pairs of the class of r that are not in out. Every term of this sum is nonnegative. A term is zero if and only if a+b = c'), p.15; quantitative strengthening

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Quantitative strengthening of Claim 5.1, p.15: if `out ⊆ cls` (the output of `Recover(r)`
inside the class of `r = c mod p`), then the certification gap `Φ(c) - Φ̂(c)` is at least the
number of pairs of the class that are missing from `out` and whose sum differs from `c`. So the
check not only detects an incomplete output, it bounds how many relevant pairs are missing. -/
theorem phi_gap_counts_missed (cls out : Finset (ℤ × ℤ)) (c : ℤ) (h : out ⊆ cls) :
    (((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card : ℤ) ≤
      ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
