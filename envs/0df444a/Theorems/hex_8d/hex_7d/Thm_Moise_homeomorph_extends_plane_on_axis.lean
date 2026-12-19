-- Prove2me | Theorems.hex_8d.hex_7d.Thm_Moise_homeomorph_extends_plane_on_axis
-- name    : Moise.homeomorph_extends_plane_on_axis
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T15:00:13.706517+00:00
-- url     : https://prove2.me/theorems/8d7de3a8-f518-5de0-9ec3-abe8f9f3c5a7
-- title:
--   Homeomorphisms of totally disconnected compacta on the x-axis extend to the plane
-- statement:
--   Compact totally disconnected sets A, B on the x-axis of the plane: any homeomorphism A -> B extends to a homeomorphism of the plane (not nec. preserving the axis).
-- source:
--   child lemma of Moise.totally_disconnected_homeomorph_extends_plane

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.UnitInterval

theorem Moise.homeomorph_extends_plane_on_axis
    (A B : Set (EuclideanSpace ℝ (Fin 2)))
    (hA : IsCompact A) (hB : IsCompact B)
    (hAd : IsTotallyDisconnected A) (hBd : IsTotallyDisconnected B)
    (hA0 : ∀ x ∈ A, x 1 = 0) (hB0 : ∀ x ∈ B, x 1 = 0)
    (f : A ≃ₜ B) :
    ∃ F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x : A, F x.1 = (f x).1 := by sorry
