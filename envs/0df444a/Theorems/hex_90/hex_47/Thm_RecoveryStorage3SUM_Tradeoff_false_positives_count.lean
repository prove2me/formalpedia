-- Prove2me | Theorems.hex_90.hex_47.Thm_RecoveryStorage3SUM_Tradeoff_false_positives_count
-- name    : RecoveryStorage3SUM.Tradeoff.false_positives_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:35:58.596061+00:00
-- url     : https://prove2.me/theorems/90473904-5089-4b8a-a630-da1c3cca1ae4
-- title:
--   Section 1.1: $\sum_{q}\#\{\text{false positives of } c \bmod q\}\le |A||B|D$
-- statement:
--   False positives of a target modulo a random prime, in counting form, from Section 1.1 ('In expectation, each target has $O(n^2/p)$ false positives'), p.3.
--
--   Let $A,B\subseteq\mathbb Z$ be finite, let $\mathcal P$ be a finite set of primes, and let $c\in\mathbb Z$ be a target. A *false positive* of $c$ modulo $q$ is a pair $(a,b)\in A\times B$ with $a+b\ne c$ but $a+b\equiv c\pmod q$. Suppose every nonzero integer is divisible by at most $D$ members of $\mathcal P$. Then
--
--   $$\sum_{q\in\mathcal P}\bigl|\{(a,b)\in A\times B:\ a+b\ne c,\ q\mid a+b-c\}\bigr|\le|A|\,|B|\,D .$$
--
--   Dividing by $|\mathcal P|$: for a uniformly random $q\in\mathcal P$, the expected number of false positives of $c$ is at most $|A||B|D/|\mathcal P|$. With $|A|=|B|=n$, a bound $D=O(\log n)$ for differences of size $n^{O(1)}$, and $\Theta(R/\log R)$ primes in $[R,2R]$, this recovers the $\tilde O(n^2/p)$ estimate of the overview, the same calculation as in Lemma 2.2.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 1.1 ('these pairs are called the false positives of c. In expectation, each target has O(n^2/p) false positives'), p.3; Lemma 2.2, p.6

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 1.1, p.3 ("In expectation, each target has `O(n²/p)` false positives"), counting
form: if every nonzero integer is divisible by at most `D` primes of the finite set `Pr`, then
summed over `q ∈ Pr` the number of false positives of `c` (pairs `(a,b) ∈ A × B` with
`a + b ≠ c` and `a + b ≡ c (mod q)`) is at most `|A| |B| D`. -/
theorem false_positives_count (A B : Finset ℤ) (Pr : Finset ℕ) (c : ℤ) (D : ℕ)
    (hD : ∀ u : ℤ, u ≠ 0 → (Pr.filter (fun q : ℕ => (q : ℤ) ∣ u)).card ≤ D) :
    ∑ q ∈ Pr, ((A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c ∧ (q : ℤ) ∣ x.1 + x.2 - c)).card ≤
      A.card * B.card * D := by sorry

end RecoveryStorage3SUM.Tradeoff
