-- Prove2me | Theorems.hex_9f.hex_d4.Thm_RecoveryStorage3SUM_Tradeoff_certified_two_targets
-- name    : RecoveryStorage3SUM.Tradeoff.certified_two_targets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:12:29.255605+00:00
-- url     : https://prove2.me/theorems/9fd45957-5ce8-57ee-bc84-ac442719282b
-- title:
--   Claim 5.1: certified for two targets $c\ne c'$ $\Rightarrow$ out is the whole class
-- statement:
--   A run certified for two distinct targets has recovered its whole residue class (Claim 5.1, p.15).
--
--   Let $P\subseteq\mathbb Z^2$ be the class of $r$ (the pairs $(a,b)$ with $a+b\equiv r\pmod p$), let $O\subseteq P$ be the output of $\mathrm{Recover}(r)$, and let $c\neq c'$ be two targets. If the certification check holds for both targets,
--
--   $$\sum_{(a,b)\in P}(a+b-c)^2=\sum_{(a,b)\in O}(a+b-c)^2\quad\text{and}\quad\sum_{(a,b)\in P}(a+b-c')^2=\sum_{(a,b)\in O}(a+b-c')^2,$$
--
--   then $P\subseteq O$, i.e. the output is the entire class.
--
--   By Claim 5.1, the check for $c$ means that every pair missing from the output sums to $c$. Consequently, whenever the output misses at least one pair of its class, the run is certified for at most one target of that residue class. Distinct targets sharing a residue can be certified together only by a run that recovered every pair of the class.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Claim 5.1 (equality Φ(c) = Φ̂(c) iff out contains every pair of the class of r whose sum differs from c), p.15; consequence for two targets

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Certification for two targets (Claim 5.1, p.15): if a run's output `O ⊆ P` (the class of `r`)
passes the check `Φ = Φ̂` for two distinct targets `c ≠ c'`, then `O` is the whole class. -/
theorem certified_two_targets (P O : Finset (ℤ × ℤ)) (hO : O ⊆ P) (c c' : ℤ) (hc : c ≠ c')
    (h1 : ∑ x ∈ P, (x.1 + x.2 - c) ^ 2 = ∑ x ∈ O, (x.1 + x.2 - c) ^ 2)
    (h2 : ∑ x ∈ P, (x.1 + x.2 - c') ^ 2 = ∑ x ∈ O, (x.1 + x.2 - c') ^ 2) :
    P ⊆ O := by sorry

end RecoveryStorage3SUM.Tradeoff
