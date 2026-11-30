-- Prove2me | Theorems.hex_58.hex_a4.Thm_WilliamsonShmoys_exists_inclusion_maximal_P_supergraph
-- name    : WilliamsonShmoys.exists_inclusion_maximal_P_supergraph
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T10:20:37.867328+00:00
-- url     : https://prove2.me/theorems/58a496de-527b-4164-afdc-357f37700333
-- title:
--   Existence of an inclusion-maximal property-preserving supergraph
-- statement:
--   Every property-preserving supergraph family containing W has an inclusion-maximal member, since there are only finitely many graphs on V.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

set_option autoImplicit false

theorem WilliamsonShmoys.exists_inclusion_maximal_P_supergraph
    {V : Type} [Fintype V] [LinearOrder V]
    (W : SimpleGraph V) (P : SimpleGraph V → Prop)
    (hP : P W) :
    ∃ H : SimpleGraph V,
      W ≤ H ∧ P H ∧ ∀ K : SimpleGraph V, W ≤ K → H ≤ K → P K → K = H := by sorry
