-- Prove2me | Theorems.hex_4f.hex_7f.Thm_Moise_cantor_set_non_simply_connected_3d
-- name    : Moise.cantor_set_non_simply_connected_3d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:25:39.966686+00:00
-- url     : https://prove2.me/theorems/4f7f8c9a-2485-58c5-ad92-32d42a9fb179
-- title:
--   Antoine's Necklace Has Non-Simply-Connected Complement (Theorem 18.4)
-- statement:
--   There exists a Cantor set $C \subseteq \mathbb{R}^3$ (nonempty, compact, totally disconnected, without isolated points) such that $\mathbb{R}^3 \setminus C$ is not simply connected.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 18, Theorem 18.4, p. 131

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace Moise

theorem cantor_set_non_simply_connected_3d :
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)),
      C.Nonempty ∧ IsCompact C ∧ IsTotallyDisconnected C ∧
      (∀ x : C, ¬ IsOpen ({x} : Set C)) ∧
      ¬ SimplyConnectedSpace (↥(Cᶜ)) := by sorry

end Moise
