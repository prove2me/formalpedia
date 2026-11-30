-- Prove2me | Theorems.hex_74.hex_85.Thm_WilliamsonShmoys_planar_drawing_maximal_extension_6357fee1_f927_4c5b_a160_dca513168a22
-- name    : WilliamsonShmoys.planar_drawing_maximal_extension_6357fee1_f927_4c5b_a160_dca513168a22
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T02:56:39.73353+00:00
-- url     : https://prove2.me/theorems/74857495-a563-42c0-8bdd-b9dcdcc63a97
-- title:
--   Maximal planar extension with the sharp edge count
-- statement:
--   Extend the connected graph with a crossing-free drawing to a planar graph on the same vertex type that contains its edges and has exactly 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_drawing_maximal_extension_6357fee1_f927_4c5b_a160_dca513168a22
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hconn : H.Connected)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧
      K.edgeSet.ncard + 6 = 3 * Fintype.card V ∧
      H.edgeSet.ncard ≤ K.edgeSet.ncard := by sorry
