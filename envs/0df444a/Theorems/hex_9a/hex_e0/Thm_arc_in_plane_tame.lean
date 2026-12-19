-- Prove2me | Theorems.hex_9a.hex_e0.Thm_arc_in_plane_tame
-- name    : arc_in_plane_tame
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T14:16:54.564094+00:00
-- url     : https://prove2.me/theorems/9ae0fd26-e645-5bfb-b572-96f8531fc225
-- title:
--   Arcs in the plane are tame
-- statement:
--   For every topological embedding f of [0,1] into the plane there is a self-homeomorphism h of the plane with h(f(t)) on the x-axis (second coordinate 0) for all t. (Schoenflies-type theorem for arcs.)
-- source:
--   child lemma of Moise.totally_disconnected_compact_plane_tame

import Mathlib

theorem arc_in_plane_tame
    (f : unitInterval → EuclideanSpace ℝ (Fin 2)) (hf : Topology.IsEmbedding f) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ t, (h (f t)) 1 = 0 := by sorry
