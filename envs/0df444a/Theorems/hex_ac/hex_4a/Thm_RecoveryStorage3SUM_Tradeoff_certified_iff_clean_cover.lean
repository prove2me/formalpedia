-- Prove2me | Theorems.hex_ac.hex_4a.Thm_RecoveryStorage3SUM_Tradeoff_certified_iff_clean_cover
-- name    : RecoveryStorage3SUM.Tradeoff.certified_iff_clean_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:41:27.758134+00:00
-- url     : https://prove2.me/theorems/ac4a07eb-9a5c-550d-b7bf-d26546b64768
-- title:
--   Converse of Claim 5.2: certified $\iff$ clean on the class and $out\supseteq M_r\setminus\{a+b=c\}$
-- statement:
--   Certification characterized as cleanness plus coverage, a converse to the second statement of Claim 5.2, Section 5.3, p.16.
--
--   Let $\mathrm{cls}\subseteq\mathbb Z\times\mathbb Z$ be a finite set of pairs (the class of $r$), let $C^\star$ be the marked set, let $c$ be a target, and let $\mathrm{out}\subseteq M_r=\{(a,b)\in\mathrm{cls}: a+b\notin C^\star\}$, as guaranteed by Observation 4.5. Then
--
--   $$\widehat\Phi(c)=\sum_{(a,b)\in\mathrm{out}}(a+b-c)^2=\sum_{(a,b)\in\mathrm{cls}}(a+b-c)^2=\Phi(c)$$
--
--   holds if and only if
--
--   1. every pair $(a,b)\in\mathrm{cls}$ with $a+b\in C^\star$ has $a+b=c$ (the run is clean for $c$ on its class), and
--   2. every pair $(a,b)\in\mathrm{cls}$ with $a+b\notin C^\star$ and $a+b\ne c$ belongs to $\mathrm{out}$.
--
--   Claim 5.2 uses the direction 'clean and $\mathrm{out}=M_r$ implies certified'. The converse shows that the check certifies nothing more: a certified run is clean on its class, and its output contains all unmarked pairs whose sum differs from $c$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Claim 5.2 and its proof ('In this run, consider a pair in the class of r whose sum differs from c. Its sum is unmarked, because in a clean run the class of r contains no marked value other than c. Hence the pair belongs to M_r = out. By Claim 5.1, the run is certified for c'), p.16 (converse direction); Observation 4.5, p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Converse of Claim 5.2, second statement, p.16: for an output `out ⊆ M_r` (unmarked pairs
of the class `cls`), the run is certified (`Φ̂(c) = Φ(c)`) if and only if (1) the class is clean
for `c` (every marked sum in it equals `c`) and (2) `out` contains every unmarked pair of the
class whose sum differs from `c`. -/
theorem certified_iff_clean_cover (cls out : Finset (ℤ × ℤ)) (marked : Finset ℤ) (c : ℤ)
    (hout : out ⊆ cls.filter (fun x => x.1 + x.2 ∉ marked)) :
    (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) = ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 ↔
      (∀ x ∈ cls, x.1 + x.2 ∈ marked → x.1 + x.2 = c) ∧
        (∀ x ∈ cls, x.1 + x.2 ∉ marked → x.1 + x.2 ≠ c → x ∈ out) := by sorry

end RecoveryStorage3SUM.Tradeoff
