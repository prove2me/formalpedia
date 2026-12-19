-- Prove2me | Theorems.hex_8e.hex_1e.Thm_SimpleGraph_isDegenerate_iff_exists_equiv_fin
-- name    : SimpleGraph.isDegenerate_iff_exists_equiv_fin
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:50.295338+00:00
-- url     : https://prove2.me/theorems/8e1ed767-8c15-5eeb-9ca1-2658c69aefcd
-- title:
--   Degeneracy via an ordering of Fin n
-- statement:
--   $G$ is $d$-degenerate iff some ordering $\mathrm{Fin}\,n \simeq V$ is a $d$-degeneracy ordering.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L186-L203

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V W : Type*}

theorem SimpleGraph.isDegenerate_iff_exists_equiv_fin {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔ ∃ (n : ℕ) (ord : Fin n ≃ V), G.IsDegeneracyOrdering d ord := by sorry
