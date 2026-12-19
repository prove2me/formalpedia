-- Prove2me | Theorems.hex_8a.hex_c0.Thm_PulseBarrier_mixture_barrier
-- name    : PulseBarrier.mixture_barrier
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T21:36:15.918224+00:00
-- url     : https://prove2.me/theorems/8ac09a08-e0c8-5e25-9714-25256795cad2
-- title:
--   A lower bound of 3.2879101 for the two-regime pulse schedule cost
-- statement:
--   Consider the pulse schedule with cumulative alphabet, uniform and continuation log costs $S,B,X$ on $[0,K]$. Its prefix mixes sizes 4 and 8 up to $p$, its tail sizes 2 and 4. In the prefix $R$ records time spent on 8, and in the tail increments of $U$ record time spent on 4. Assume the displayed mixture formulas with $c,e$ in the given enclosures for $\log_2(3/2),\log_2(7/6)$, monotone $X$, $0\le X(t)\le t/2$, the interval inverse constraint in the tail, and packing $S(t)-2X(t)\le (S-B)(X(t))$. Then $3+[B(p)+2(B(K)-B(p))-(K-p)]/K\ge 3.2879101$ for any number of subdivisions. This bounds the schedule cost expression only. It gives no general lower bound for perfect CDS.
-- source:
--   AI-assisted analysis of the schedule inequalities in Kevin Bogner’s four-phase perfect CDS construction (https://prove2.me/theorems/662ede07-bc6b-5b10-ba8b-d4e8d9fb9474). The schedule lower bound is a separate argument.

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

theorem PulseBarrier.mixture_barrier {K p c e : ℝ} {S B X R U : ℝ → ℝ}
    (hc : 0.58496250072115 ≤ c ∧ c ≤ 0.58496250072116)
    (he : 0.22239242133644 ≤ e ∧ e ≤ 0.22239242133645)
    (hk : 0 < K) (hp : 0 ≤ p) (hpk : p ≤ K)
    (hm : Monotone X)
    (hr : ∀ u v, 0 ≤ u → u ≤ v → v ≤ p → R u ≤ R v)
    (hs : ∀ t, 0 ≤ t → t ≤ K → 0 ≤ X t ∧ X t ≤ t / 2)
    (pack : ∀ t, 0 ≤ t → t ≤ K → S t - 2*X t ≤ S (X t) - B (X t))
    (hpre : ∀ t, 0 ≤ t → t ≤ p →
      X t = B t ∧ 0 ≤ R t ∧ R t ≤ t ∧ S t = t + R t ∧ B t = (1-c)*t - e*R t)
    (tail : ∀ u v, p ≤ u → u ≤ v → v ≤ K →
      X v - X u + (v-u) ≤ 2*(B v - B u) ∧
      0 ≤ U v - U u ∧ S v - S u = U v - U u ∧ B v - B u = v-u-c*(U v-U u)) :
    0.2879101*K ≤ B p + 2*(B K - B p) - (K - p) := by sorry
