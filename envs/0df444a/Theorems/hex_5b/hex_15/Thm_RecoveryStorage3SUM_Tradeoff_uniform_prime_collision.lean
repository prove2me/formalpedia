-- Prove2me | Theorems.hex_5b.hex_15.Thm_RecoveryStorage3SUM_Tradeoff_uniform_prime_collision
-- name    : RecoveryStorage3SUM.Tradeoff.uniform_prime_collision
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:37:50.461284+00:00
-- url     : https://prove2.me/theorems/5b15ff0f-fb6c-570a-95cc-0096d1364d13
-- title:
--   Lemma 2.2: $\Pr_q[q\mid d]\le\log|d|/(|\mathcal P|\log P)$ for a uniform prime
-- statement:
--   Collision probability modulo a uniform random prime, Lemma 2.2 ([KPS25], Lem. 2.2), Section 2, p.5.
--
--   Let $d\in\mathbb Z$ with $d\ne0$, let $P\ge2$, and let $\mathcal P$ be a nonempty finite set of primes, each at least $P$. If $q$ is drawn uniformly from $\mathcal P$, then
--
--   $$\Pr[q\mid d]=\frac{|\{q\in\mathcal P:\ q\mid d\}|}{|\mathcal P|}\le\frac{\log|d|}{|\mathcal P|\,\log P}.$$
--
--   For distinct integers $u\ne v$ bounded by $n^{O(1)}$, put $d=u-v$ and let $\mathcal P$ be the primes of the sampling range $[R,2R]$, so $P=R$ and $|\mathcal P|=\Theta(R/\log R)$. Then $\Pr[u\equiv_q v]\le\log|u-v|/(|\mathcal P|\log R)=O(\log n/R)$, which is Lemma 2.2.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 2, Lemma 2.2 (from [KPS25], Lem. 2.2: 'Pr[u = v mod p] = O(log n / R)' for a uniformly random prime p in [R, 2R]), p.5

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lemma 2.2 ([KPS25, Lem. 2.2]), p.5, probability form: for a uniformly random prime `q` from a
nonempty finite set `Pr` of primes all at least `P ≥ 2` (e.g. the primes of `[R, 2R]`), and
`d = u - v ≠ 0`, `Pr[q ∣ d] = |{q ∈ Pr : q ∣ d}| / |Pr| ≤ log |d| / (|Pr| log P)`. -/
theorem uniform_prime_collision (d : ℤ) (hd : d ≠ 0) (Pr : Finset ℕ) (P : ℕ) (hP : 2 ≤ P)
    (hPr : ∀ q ∈ Pr, q.Prime ∧ P ≤ q) (hne : Pr.Nonempty) :
    ((Pr.filter (fun q : ℕ => (q : ℤ) ∣ d)).card : ℝ) / Pr.card ≤
      Real.log (d.natAbs : ℝ) / (Real.log P * Pr.card) := by sorry

end RecoveryStorage3SUM.Tradeoff
