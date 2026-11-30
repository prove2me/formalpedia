-- Prove2me | Theorems.hex_d5.hex_a0.Thm_CountingLinExt33_deadline_successor_updates
-- name    : CountingLinExt33.deadline_successor_updates
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T14:11:30.359266+00:00
-- url     : https://prove2.me/theorems/d5a0e44f-1399-5841-bf80-945d80e58b35
-- title:
--   Enumerating the weighted successors of a deadline-DP state
-- statement:
--   Given the Boolean strict-comparability tables of an order and its compatible pattern order, each deadline-DP state has a finite list of weighted successor updates. The list has at most $2n+1$ entries. For every destination, the sum of its entries equals the current count times the published transition weight.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725, §3.3, p. 5 (manuscript SHA-256 39412ca809373354a3204902e557fcbbf0ccc309475c4497e8c25ee9ef151825). This is an explicit move enumeration for the published deadline-DP edge weights.

import Mathlib
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders

namespace CountingLinExt33

theorem deadline_successor_updates (n : ℕ) (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (g : Fin n → Option (Fin n))
    (hg : CountingLinExt33.Main.Compatible P B g)
    (R Q : Fin n → Fin n → Bool)
    (hR : ∀ i j, R i j = true ↔ P.lt i j)
    (hQ : ∀ i j, Q i j = true ↔ (CountingLinExt33.Main.patternOrder P B g hg).lt i j) :
    ∃ emit : CountingLinExt33.Main.DPState n → ℕ → List (CountingLinExt33.Main.DPState n × ℕ),
      (∀ s a, (emit s a).length ≤ 2 * n + 1) ∧
      (∀ s a t, ((emit s a).map (fun u => if u.1 = t then u.2 else 0)).sum =
        a * CountingLinExt33.Main.dpEdge P B g hg s t) := by sorry
end CountingLinExt33
