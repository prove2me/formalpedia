-- Prove2me | Theorems.hex_d1.hex_c4.Thm_SimpleGraph_brooks_strong_ind
-- name    : SimpleGraph.brooks_strong_ind
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:15.799301+00:00
-- url     : https://prove2.me/theorems/d1c4016b-0dae-5913-a1d3-d80a6ec52393
-- title:
--   Brooks's theorem by strong induction
-- statement:
--   For $k \ge 3$, every finite graph with all degrees at most $k$ and no $K_{k+1}$ is $k$-colourable (stated for induction on the number of vertices).
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L1213-L1263

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}

theorem SimpleGraph.brooks_strong_ind {k : ℕ} (hk : 3 ≤ k) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v, G.degree v ≤ k) → G.CliqueFree (k + 1) → G.Colorable k := by sorry
