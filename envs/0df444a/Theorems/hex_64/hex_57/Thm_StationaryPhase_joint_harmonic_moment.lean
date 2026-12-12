-- Prove2me | Theorems.hex_64.hex_57.Thm_StationaryPhase_joint_harmonic_moment
-- name    : StationaryPhase.joint_harmonic_moment
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T10:57:10.843378+00:00
-- url     : https://prove2.me/theorems/64571114-46f8-565c-a0f8-7b7040b25da4
-- title:
--   Low joint harmonics of two additive phases on units modulo a square
-- statement:
--   Let $p,q$ be odd primes, put $n=pq$, and suppose $w$ modulo $n^2$ reduces to $1$ modulo $p$ and $-1$ modulo $q$. For $a$ uniform among the units modulo $n^2$, put $U=e_{n^2}(2a)$ and $V=e_{n^2}(2aw)$.
--
--   For integers $j,k$ with $|j|+|k|<\min(p,q)$,
--   $$
--   \mathbb E[U^j V^k]=
--   \begin{cases}
--   1 & j=k=0,\\
--   0 & \text{otherwise}.
--   \end{cases}
--   $$
--   [Helfgott, *Vinogradov's three primes theorem*, equation (2.33)](https://www.homepages.ucl.ac.uk/~ucahpet/Vino3Primes.pdf#page=40)
-- source:
--   Stationary cubic evaluator audit, joint unit harmonics (Lean handoff S5). Ramanujan-sum background: Helfgott, Vinogradov’s three primes theorem, equation (2.33), https://www.homepages.ucl.ac.uk/~ucahpet/Vino3Primes.pdf#page=40

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators

theorem StationaryPhase.joint_harmonic_moment (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp₂ : p ≠ 2) (hq₂ : q ≠ 2)
    (w : ZMod ((p * q) * (p * q)))
    (hwp : ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ _)) (ZMod p) w = 1)
    (hwq : ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ _)) (ZMod q) w = -1)
    (j k : ℤ) (hband : j.natAbs + k.natAbs < min p q) :
    let R := ZMod ((p * q) * (p * q))
    (∑ u : Rˣ, (ZMod.stdAddChar ((u : R) * 2)) ^ j *
      (ZMod.stdAddChar ((u : R) * (2 * w))) ^ k) / (Fintype.card Rˣ : ℂ) =
        if j = 0 ∧ k = 0 then 1 else 0 := by sorry
