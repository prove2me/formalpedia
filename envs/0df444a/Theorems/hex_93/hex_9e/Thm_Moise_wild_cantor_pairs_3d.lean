-- Prove2me | Theorems.hex_93.hex_9e.Thm_Moise_wild_cantor_pairs_3d
-- name    : Moise.wild_cantor_pairs_3d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:26:20.745856+00:00
-- url     : https://prove2.me/theorems/939ecf6d-efb0-53a9-994c-79a9308272f8
-- title:
--   Non-Extendable Homeomorphism Between Cantor Sets in R^3 (Theorem 18.5)
-- statement:
--   There exist Cantor sets $C_1, C_2 \subseteq \mathbb{R}^3$ and a homeomorphism $f : C_1 \simeq_t C_2$ that does not extend to any self-homeomorphism $F : \mathbb{R}^3 \simeq_t \mathbb{R}^3$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 18, Theorem 18.5, p. 131

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected

namespace Moise

theorem wild_cantor_pairs_3d :
    ∃ C₁ C₂ : Set (EuclideanSpace ℝ (Fin 3)),
      C₁.Nonempty ∧ IsCompact C₁ ∧ IsTotallyDisconnected C₁ ∧
      (∀ x : C₁, ¬ IsOpen ({x} : Set C₁)) ∧
      C₂.Nonempty ∧ IsCompact C₂ ∧ IsTotallyDisconnected C₂ ∧
      (∀ x : C₂, ¬ IsOpen ({x} : Set C₂)) ∧
      ∃ f : C₁ ≃ₜ C₂, ¬ ∃ F : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        ∀ x : C₁, F x.1 = (f x).1 := by sorry

end Moise
