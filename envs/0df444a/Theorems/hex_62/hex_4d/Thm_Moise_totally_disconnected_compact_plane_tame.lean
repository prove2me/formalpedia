-- Prove2me | Theorems.hex_62.hex_4d.Thm_Moise_totally_disconnected_compact_plane_tame
-- name    : Moise.totally_disconnected_compact_plane_tame
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:56:15.110579+00:00
-- url     : https://prove2.me/theorems/624d1a0a-c224-5024-b7b8-f0cd8389b481
-- title:
--   Tameness of totally disconnected compact sets in $\mathbb{R}^2$
-- statement:
--   Let $X \subseteq \mathbb{R}^2$ be a compact, totally disconnected subset. Then there exists a homeomorphism $h : \mathbb{R}^2 \to \mathbb{R}^2$ mapping $X$ into the horizontal axis $\mathbb{R} \times \{0\}$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 13, Theorem 7 (and Ch. 12, Theorem 6), pp. 86, 93–96.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected

namespace Moise

theorem totally_disconnected_compact_plane_tame
    (X : Set (EuclideanSpace ℝ (Fin 2)))
    (hcomp : IsCompact X) (hdisc : IsTotallyDisconnected X) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x ∈ X, (h x) 1 = 0 := by sorry

end Moise
