-- Prove2me | Theorems.hex_d1.hex_9f.Thm_WilliamsonShmoys_maximal_planar_extension__p2m_9ca2ebd3_f99a_4019_8342_a41927f598bc_a3
-- name    : WilliamsonShmoys.maximal_planar_extension__p2m_9ca2ebd3_f99a_4019_8342_a41927f598bc_a3
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T06:53:19.405639+00:00
-- url     : https://prove2.me/theorems/d19fe924-8be5-4905-9de7-834ee0c8d168
-- title:
--   Existence of a maximal drawable supergraph
-- statement:
--   Every drawable finite graph has a drawable supergraph on the same vertex set that is maximal under edge inclusion.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_extension__p2m_9ca2ebd3_f99a_4019_8342_a41927f598bc_a3
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : HasPlanarDrawingOn H) :
    ∃ (K : SimpleGraph V) (dK : DecidableRel K.Adj),
      (letI : DecidableRel K.Adj := dK
       HasPlanarDrawingOn K ∧
       (∀ (L : SimpleGraph V) [DecidableRel L.Adj],
         HasPlanarDrawingOn L →
         K.edgeFinset ⊆ L.edgeFinset →
         K.edgeFinset = L.edgeFinset) ∧
       H.edgeFinset ⊆ K.edgeFinset) := by sorry
