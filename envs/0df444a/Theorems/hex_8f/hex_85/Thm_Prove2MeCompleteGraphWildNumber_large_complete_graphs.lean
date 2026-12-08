-- Prove2me | Theorems.hex_8f.hex_85.Thm_Prove2MeCompleteGraphWildNumber_large_complete_graphs
-- name    : Prove2MeCompleteGraphWildNumber.large_complete_graphs
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:37:18.164911+00:00
-- url     : https://prove2.me/theorems/8f85627f-f347-55ee-b957-9225cb9ca925
-- title:
--   The exact wild number for every minimum proper edge coloring
-- statement:
--   For n≥155 and every proper edge coloring of K_n using n−1 colors at even n and n colors at odd n, the least number of edges added to every color class to make them all spanning connected is floor(4·ceil(n/2)/3). [Original source](https://arxiv.org/html/2610.22142v1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/wild-number-complete-graphs/IMPROVEMENT.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/wild-number-complete-graphs/README.md)
-- source:
--   Dawkins–Nappo–Tong–Zimbizi, Conjecture 6.1, proved range n≥155, https://arxiv.org/html/2610.22142v1

import Definitions.hex_48.hex_4f.Def_Prove2MeCompleteGraphWildNumber

open Prove2MeCompleteGraphWildNumber

open scoped BigOperators

theorem Prove2MeCompleteGraphWildNumber.large_complete_graphs (n : ℕ) (hn : 155 ≤ n) (c : CompleteEdge n → Fin (colors n)) (hc : Proper c) :
    IsLeast {j | ∃ W : Set (Sym2 (Fin n)), W ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet ∧
      ColorConnecting c W ∧ j=Set.ncard W} (4*((n+1)/2)/3) := by sorry
