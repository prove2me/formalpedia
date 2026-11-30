-- Prove2me | Theorems.hex_c8.hex_f0.Thm_RecoveryStorage3SUM_Tradeoff_clean_iff_middle_zero
-- name    : RecoveryStorage3SUM.Tradeoff.clean_iff_middle_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:09:29.856721+00:00
-- url     : https://prove2.me/theorems/c8f0c703-5ccb-5cbe-90f2-e5177a92d8ee
-- title:
--   Clean for $c$ iff the middle term of Eq. (1) always vanishes
-- statement:
--   Clean runs are exactly the runs that kill the middle term of Eq. (1), Section 1.1 (p.5) and Claim 4.9 (p.13).
--
--   Let $C^\star\subseteq\mathbb Z$ be the marked set, $p$ the prime of a run, and $c$ a target. Call the run clean for $c$ if every marked value $c'\in C^\star$ with $c'\equiv c\pmod p$ satisfies $c'=c$. Then the run is clean for $c$ if and only if, for every finite set $Q$ of integer pairs all of whose sums are congruent to $c$ modulo $p$,
--
--   $$\bigl|\{(a,b)\in Q:\ a+b\in C^\star,\ a+b\ne c\}\bigr|=0.$$
--
--   This is the paper's third challenge: the middle term in (1), the pairs with other marked sums, may be nonzero in general, in which case the class must contain a marked value other than $c$. In a clean run every pair counted by $\mathrm{cong}(r)$ whose sum differs from $c$ has an unmarked sum.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 1.1 ('A third challenge is to ensure that the middle term in (1) is zero ... clean run'), p.5; Claim 4.9, p.13

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 1.1 (third challenge), p.5, and Claim 4.9: a run is clean for `c` (every marked `c'`
with `c' ≡ c (mod p)` equals `c`) iff the middle term of Eq. (1) — the number of pairs with a marked
sum other than `c` — vanishes for every set `Q` of pairs in the residue class of `c`. -/
theorem clean_iff_middle_zero (Cs : Finset ℤ) (p c : ℤ) :
    (∀ c' ∈ Cs, c' % p = c % p → c' = c) ↔
      ∀ Q : Finset (ℤ × ℤ), (∀ x ∈ Q, (x.1 + x.2) % p = c % p) →
        (Q.filter (fun x => x.1 + x.2 ∈ Cs ∧ x.1 + x.2 ≠ c)).card = 0 := by sorry

end RecoveryStorage3SUM.Tradeoff
