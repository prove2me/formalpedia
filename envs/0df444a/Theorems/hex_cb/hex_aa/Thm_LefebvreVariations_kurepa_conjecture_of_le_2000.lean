-- Prove2me | Theorems.hex_cb.hex_aa.Thm_LefebvreVariations_kurepa_conjecture_of_le_2000
-- name    : LefebvreVariations.kurepa_conjecture_of_le_2000
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:16:45.035452+00:00
-- url     : https://prove2.me/theorems/cbaa65bc-9f90-41f4-8218-9f44251cc939
-- title:
--   Lefebvre's variations, No. 284 — on a theme by Kurepa: no odd prime p <= 2000 divides the left factorial !p = 0! + 1! + ... + (p-1)!
-- statement:
--   Let $p\le 2000$ be an odd prime. Then
--   $$ p \nmid \sum_{j=0}^{p-1} j! . $$
--
--   This is Kurepa's left factorial conjecture ($\gcd(!n,n)=2$ for $n>1$, equivalently $p\nmid\,!p$ for odd primes $p$) restricted to $p\le 2000$. The conjecture has been checked by computer far beyond this range, so the statement is true; it is a finite computation of $\sum_{j<p} j! \bmod p$ for the 302 odd primes up to 2000.
--
--   **Formalization Note** The sum is over `Finset.range p` (so $j=0,\dots,p-1$, with $0!=1$) in `ℤ`, and divisibility is `(p : ℤ) ∣ …`, exactly as in the parent `kurepa_conjecture`; the only addition is the hypothesis `p ≤ 2000`.
--
--   **Why this is a variation.** A variation of the open platform problem kurepa_conjecture, played at its first non-trivial finite range: all odd primes p <= 2000, stated in the parent's own formulation (the integer sum of j! over range p). It is the finite computation any counterexample search starts from; no formal link to the parent is claimed beyond adding the hypothesis p <= 2000.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   D. Kurepa, On the left factorial function !n, Math. Balkanica 1 (1971), 147-153 (cited from memory). Computer verification: Andrejic, Bostan, Tatarevic, Improved algorithms for left factorial residues (arXiv 1904.09196) report no odd prime p < 2^40 with p | !p (confirmed by web search). The range p <= 2000 was re-checked directly in Python for this statement.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations
theorem kurepa_conjecture_of_le_2000 (p : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hle : p ≤ 2000) :
    ¬ (p : ℤ) ∣ ∑ j ∈ Finset.range p, (Nat.factorial j : ℤ) := by sorry
end LefebvreVariations
