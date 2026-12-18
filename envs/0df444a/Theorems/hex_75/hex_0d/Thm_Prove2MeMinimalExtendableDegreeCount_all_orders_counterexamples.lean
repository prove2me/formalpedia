-- Prove2me | Theorems.hex_75.hex_0d.Thm_Prove2MeMinimalExtendableDegreeCount_all_orders_counterexamples
-- name    : Prove2MeMinimalExtendableDegreeCount.all_orders_counterexamples
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:51.401005+00:00
-- url     : https://prove2.me/theorems/750dc735-5a27-5808-b04f-ffcf68763291
-- title:
--   Counterexamples for every k and every order in the explicit range
-- statement:
--   For every k≥3 and every even n between 4k+4 and 6k−2 inclusive, there is a minimal k-extendable bipartite graph on n vertices. If m counts its edges and d counts its degree-(k+1) vertices, then (2k−1)d < 2(m−n+2k). [Original source](https://arxiv.org/html/2404.06445v3#S8.SS1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/mallik-diwan-kothari-degree-count/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/mallik-diwan-kothari-degree-count/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/MallikDegreeTheorems.lean)
-- source:
--   Mallik, Diwan and Kothari, Extremal minimal bipartite matching covered graphs, Conjecture 8.9, https://arxiv.org/html/2404.06445v3#S8.SS1

import Definitions.hex_08.hex_af.Def_Prove2MeMinimalExtendableDegreeCount

open Prove2MeMinimalExtendableDegreeCount

open scoped BigOperators

theorem Prove2MeMinimalExtendableDegreeCount.all_orders_counterexamples (k n : ℕ) (hk : 3 ≤ k) (he : Even n) (hl : 4*k+4 ≤ n) (hu : n ≤ 6*k-2) :
    ∃ G : SimpleGraph (Fin n), Bipartite G ∧ MinimalExtendable G k ∧
      (2*(k : ℤ)-1) * (degreeCount G (k+1) : ℤ) <
        2*((G.edgeSet.ncard : ℤ) - n + 2*(k : ℤ)) := by sorry
