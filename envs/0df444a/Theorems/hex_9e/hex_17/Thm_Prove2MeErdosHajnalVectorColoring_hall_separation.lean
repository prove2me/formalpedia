-- Prove2me | Theorems.hex_9e.hex_17.Thm_Prove2MeErdosHajnalVectorColoring_hall_separation
-- name    : Prove2MeErdosHajnalVectorColoring.hall_separation
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:35:28.554117+00:00
-- url     : https://prove2.me/theorems/9e1703cb-422f-5058-ac5a-51a7d057b31b
-- title:
--   Hall ratio at most 4+ε with growing vector chromatic number
-- statement:
--   There is an absolute c>0 so that for each ε>0 and all sufficiently large n, some graph on at most n vertices has Hall ratio at most 4+ε and has no vector t-coloring for any 1<t<c√log log n. [Finite separation proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hajnal-szemeredi-independence/vector-hall.md) [Original source](https://users.renyi.hu/~p_erdos/1982-11.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hajnal-szemeredi-independence/PROOF.md)
-- source:
--   Erdős–Hajnal–Szemerédi, independence-ratio problem and the vector-coloring strengthening, https://users.renyi.hu/~p_erdos/1982-11.pdf

import Definitions.hex_a3.hex_07.Def_Prove2MeErdosHajnalVectorColoring

open Prove2MeErdosHajnalVectorColoring

open scoped BigOperators

theorem Prove2MeErdosHajnalVectorColoring.hall_separation :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, m ≤ n ∧ ∃ G : SimpleGraph (Fin m), HallBound G (4+ε) ∧
        ∀ t : ℝ, 1 < t → t < c*Real.sqrt (Real.log (Real.log n)) → ¬ VectorColor G t := by sorry
