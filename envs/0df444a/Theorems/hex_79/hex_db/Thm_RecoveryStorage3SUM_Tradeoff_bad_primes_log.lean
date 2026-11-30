-- Prove2me | Theorems.hex_79.hex_db.Thm_RecoveryStorage3SUM_Tradeoff_bad_primes_log
-- name    : RecoveryStorage3SUM.Tradeoff.bad_primes_log
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:19:10.964135+00:00
-- url     : https://prove2.me/theorems/79dba3f2-d0b1-5c19-ac43-f76ca6232c7d
-- title:
--   Lemma 2.2: at most $\log|d|/\log P$ primes $q\ge P$ divide $d\ne0$
-- statement:
--   Few primes make two integers collide, Lemma 2.2 ([KPS25], Lem. 2.2), Section 2, p.5, counting form.
--
--   Let $d\in\mathbb Z$ with $d\ne0$, let $P\ge2$, and let $S$ be a finite set of primes such that every $q\in S$ satisfies $q\ge P$ and $q\mid d$. Then
--
--   $$|S|\le\frac{\log|d|}{\log P}.$$
--
--   Apply this with $d=u-v$ for distinct integers $u,v$ bounded by $n^{O(1)}$, and with $P=R$ the lower end of the sampling range $[R,2R]$. The primes of the range with $u\equiv v\pmod q$ number at most $\log|u-v|/\log R=O(\log n/\log R)$. The range contains $\Theta(R/\log R)$ primes, so a uniformly random prime from it gives $\Pr[u\equiv_p v]=O(\log n/R)$, which is Lemma 2.2.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 2, Lemma 2.2 (from [KPS25], Lem. 2.2), p.5

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lemma 2.2 ([KPS25, Lem. 2.2]), p.5, counting form: for `d = u - v ≠ 0`, the set `S` of primes
`q ≥ P` (`P ≥ 2`) dividing `d` — the primes of the sampling range for which `u ≡ v (mod q)` — has
`|S| ≤ log |d| / log P`. -/
theorem bad_primes_log (d : ℤ) (hd : d ≠ 0) (S : Finset ℕ) (P : ℕ) (hP : 2 ≤ P)
    (hS : ∀ q ∈ S, q.Prime ∧ P ≤ q ∧ (q : ℤ) ∣ d) :
    (S.card : ℝ) ≤ Real.log (d.natAbs : ℝ) / Real.log P := by sorry

end RecoveryStorage3SUM.Tradeoff
