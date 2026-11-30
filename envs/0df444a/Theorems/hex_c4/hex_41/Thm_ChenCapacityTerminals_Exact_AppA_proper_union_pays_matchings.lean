-- Prove2me | Theorems.hex_c4.hex_41.Thm_ChenCapacityTerminals_Exact_AppA_proper_union_pays_matchings
-- name    : ChenCapacityTerminals.Exact.AppA.proper_union_pays_matchings
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:21:45.159534+00:00
-- url     : https://prove2.me/theorems/c44107d9-1401-56ae-8c9f-153f12729b10
-- title:
--   Proposition A.1: a nonempty proper union of target clusters pays at least $b^2W>kA$
-- statement:
--   This is the last step of the uniqueness proof in Proposition A.1: "For each odd $h$, the step $h$ traverses a Hamilton cycle on the $k$ cluster indices because $k$ is a power of two. A nonempty proper union of clusters therefore receives a whole matching for each offset. These matchings cost at least $b^2W>kA$, since $b>k$."
--
--   Index the target clusters $C_i$ by $i\in\mathbb Z/k$ with $k=2^a$. For each odd offset $h=2j+1$, $0\le j<64$, there is a perfect matching of $b$ arcs, each of capacity $bz_h$, from $C_{i+h}$ to $C_i$. For a union $\bigcup_{i\in I}C_i$, the matching for $(i,h)$ enters the union exactly when $i\in I$ and $i+h\notin I$. Let $I$ be nonempty and proper. Then:
--   1. The matchings entering the union cost at least
--   $$b^2\,W,\qquad W=\sum_{h\ \text{odd},\ h<128} z_h .$$
--   2. With the parameters of Proposition A.1 this exceeds the optimum value $\lambda=kA$. Those parameters are $k\ge128$, $d=4k$, $b=d-1$, $z_h=d+h$ and $A=bW-64$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, proof of Proposition A.1, paragraph 'Unique optimum': 'A nonempty proper union of clusters therefore receives a whole matching for each offset. These matchings cost at least b^2 W > kA, since b > k.'

import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppA

open Finset in
theorem proper_union_pays_matchings (a : ℕ) (I : Finset (ZMod (2 ^ a))) (hne : I.Nonempty) (hprop : ∃ x, x ∉ I)
    (b : ℕ) (z : ℕ → ℕ) :
    -- the offset-h matchings (b arcs of capacity b z_h from C_{i+h} into C_i, h = 2j+1 odd)
    -- entering a nonempty proper union of clusters cost at least b² W, W = Σ_h z_h ...
    (b ^ 2 * ((range 64).sum fun j => z (2 * j + 1)) ≤
      (range 64).sum fun j => I.sum fun i =>
        if i + ((2 * j + 1 : ℕ) : ZMod (2 ^ a)) ∉ I then b * (b * z (2 * j + 1)) else 0) ∧
    -- ... which, with the parameters of Proposition A.1, exceeds the optimum value λ = kA
    (∀ d A : ℕ, 128 ≤ 2 ^ a → d = 4 * 2 ^ a → b = d - 1 → (∀ h, z h = d + h) →
      A = b * ((range 64).sum fun j => d + (2 * j + 1)) - 64 →
      2 ^ a * A < (range 64).sum fun j => I.sum fun i =>
        if i + ((2 * j + 1 : ℕ) : ZMod (2 ^ a)) ∉ I then b * (b * z (2 * j + 1)) else 0) := by sorry

end ChenCapacityTerminals.Exact.AppA
