-- Prove2me | Theorems.hex_93.hex_d0.Thm_MindUpload_CycleFlow_exactCirculationFromUnorientedCounts
-- name    : MindUpload.CycleFlow.exactCirculationFromUnorientedCounts
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T22:35:28.300135+00:00
-- url     : https://prove2.me/theorems/93d00ea8-0834-5dac-be07-c1407d00a2af
-- title:
--   Exact cyclic circulation from unoriented state-transition counts
-- statement:
--   A discrete-state model uses three states $A,B,C$. A transition report pools opposite directions: it gives $a,b,c$ transitions across the unordered pairs $\{A,B\},\{B,C\},\{C,A\}$, respectively. It also gives net departures (departures minus arrivals) $d$ at $A$ and $e$ at $B$. Self-transitions do not count. Treat the report as an aggregate of directed transition counts, without requiring that the transitions form a single observed walk.
--
--   Given an integer $k$, prove an exact criterion for a compatible table whose total count in the cycle direction $A\to B\to C\to A$ minus its total count in the reverse direction is $k$. Set
--   $$
--   p=e+b-a,\qquad q=c-a-d,\qquad
--   u=\left\lfloor p/2\right\rfloor,\qquad v=\left\lfloor q/2\right\rfloor,\qquad
--   t=k+a+b+c-2u-2v.
--   $$
--   Prove that compatibility holds if and only if $p$ and $q$ are even, $6$ divides $t$, and
--   $$
--   \max(0,-u,-v)\le t/6\le \min(a,b-u,c-v).
--   $$
--   For example, $a=b=c=2$ and $d=e=0$ are compatible with exactly $k\in\{-6,0,6\}$. Balanced net departures alone do not distinguish opposite cycle directions.
--
--   Inspired by the public LeanNeuro project’s work on reconstructing discrete states under incomplete observation. The result tests what survives directional pooling under a three-state count model; it does not identify transition order, dynamics, equilibrium, or biological causality.
-- source:
--   https://mind-upload.com/projects/leanneuro/

import Mathlib.Data.Int.Basic
import Mathlib.Order.MinMax

namespace MindUpload.CycleFlow

theorem exactCirculationFromUnorientedCounts (a b c d e k : ℤ) :
    (∃ x y z : ℤ,
      0 ≤ x ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ b ∧ 0 ≤ z ∧ z ≤ c ∧
      d = (2*x - a) - (2*z - c) ∧
      e = (2*y - b) - (2*x - a) ∧
      k = 2*(x+y+z) - (a+b+c)) ↔
    let p := e+b-a
    let q := c-a-d
    let u := p/2
    let v := q/2
    let t := k+a+b+c-2*u-2*v
    p % 2 = 0 ∧ q % 2 = 0 ∧ t % 6 = 0 ∧
      max 0 (max (-u) (-v)) ≤ t/6 ∧ t/6 ≤ min a (min (b-u) (c-v)) := by sorry

end MindUpload.CycleFlow
