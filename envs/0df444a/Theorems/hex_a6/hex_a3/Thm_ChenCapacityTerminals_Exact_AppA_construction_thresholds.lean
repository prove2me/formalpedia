-- Prove2me | Theorems.hex_a6.hex_a3.Thm_ChenCapacityTerminals_Exact_AppA_construction_thresholds
-- name    : ChenCapacityTerminals.Exact.AppA.construction_thresholds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:39:06.382361+00:00
-- url     : https://prove2.me/theorems/a6a38fac-8e47-5b45-9079-a2a0007a7923
-- title:
--   Proposition A.1: $A/32\le\tau\le A/16$, $k+d>n/d$ sources, normalized target masses $\le 3$
-- statement:
--   These are threshold facts from the "No choice of ties exposes the optimum" part of the proof of Proposition A.1.
--
--   Let $k\ge128$ be the number of target clusters, $d=4k$, $n=d^2$ and $b=d-1$. Let the optimum be $\lambda=kA$ and the scale satisfy $\lambda/2\le L\le\lambda$. Then:
--
--   1. the hierarchy threshold $\tau=L/(4d)$ satisfies $A/32\le\tau\le A/16$;
--   2. round one forms $k+d>n/d$ new source SCCs (the $k$ target cycles and the $d$ padding pairs);
--   3. an unchosen anchor covers $k$ uncovered target groups, while any target vertex covers at most $c=64<k$ groups;
--   4. if $M>86n$ (the paper derives this from $m\ge128F$), every target vertex has normalized mass
--   $$a(v)=1+\Bigl\lceil\frac{n\deg^-(v)}{M}\Bigr\rceil\le 3 ,$$
--   since cluster indegrees are $65$, and $129$ at position zero. So the cluster branch of $b$ vertices has normalized mass at most $3b<3d$, below the threshold $3d$.
--
--   In the paper: "The hierarchy threshold satisfies $A/32\le\tau\le A/16$." "In round one the $k$ target cycles and $d$ padding pairs form $k+d>n/d$ new source SCCs." "any target vertex covers at most $c<k$ groups in total." "the indegrees in a cluster are 65 and, at position zero, 129. Every target vertex has normalized mass at most three, so the entire branch also lies below the threshold $3d$."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, proof of Proposition A.1, paragraph 'No choice of ties exposes the optimum' and the following paragraph on normalized weights (indegrees 65 and 129, normalized mass at most three, threshold 3d).

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppA

theorem construction_thresholds (k d n b : ℕ) (A L : ℝ) (hk : 128 ≤ k) (hd : d = 4 * k) (hn : n = d ^ 2)
    (hb : b = d - 1) (hL1 : (k : ℝ) * A / 2 ≤ L) (hL2 : L ≤ k * A) :
    -- the hierarchy threshold τ = L/(4d) lies in [A/32, A/16]
    (A / 32 ≤ L / (4 * d) ∧ L / (4 * d) ≤ A / 16) ∧
    -- round one forms k + d > n/d new source SCCs
    n / d < k + d ∧
    -- an anchor covers k groups, a target vertex at most c = 64 < k
    64 < k ∧
    -- with M > 86 n, a target vertex (indegree at most 129) has normalized mass at most 3,
    -- so a whole cluster branch has normalized mass at most 3b < 3d
    (∀ M : ℕ, 86 * n < M → ∀ deg : ℕ, deg ≤ 129 →
      1 + ⌈(n : ℝ) * deg / M⌉₊ ≤ 3) ∧ 3 * b < 3 * d := by sorry

end ChenCapacityTerminals.Exact.AppA
