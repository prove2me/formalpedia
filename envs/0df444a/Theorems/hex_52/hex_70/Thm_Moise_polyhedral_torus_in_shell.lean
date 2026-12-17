-- Prove2me | Theorems.hex_52.hex_70.Thm_Moise_polyhedral_torus_in_shell
-- name    : Moise.polyhedral_torus_in_shell
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T11:29:25.459192+00:00
-- url     : https://prove2.me/theorems/52709893-ae8e-5d20-8af4-ff2eb3025400
-- title:
--   Polyhedral Torus in a Toroidal Shell (Theorem 30.6)
-- statement:
--   Every toroidal shell $Y \subseteq \mathbb{R}^3$ contains a finite polyhedral torus $|K|$ in its interior separating the two boundary tori of $Y$ in $\mathbb{R}^3$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 30, Theorem 30.6, p. 217

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_c2.hex_fa.Def_Moise_PLApprox3D

namespace Moise

theorem polyhedral_torus_in_shell
    (Y : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × Set.Icc (0 : ℝ) 1 ≃ₜ Y) :
    ∃ (K : EuclideanComplex 3),
      K.IsFinite ∧
      Nonempty (K.polyhedron ≃ₜ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
         Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      K.polyhedron ⊆ Subtype.val '' (φ '' {p | 0 < p.2.1 ∧ p.2.1 < 1}) ∧
      SeparatesIn K.polyhedron
        (Subtype.val '' (φ '' {p | p.2.1 = 0}))
        (Subtype.val '' (φ '' {p | p.2.1 = 1})) := by sorry

end Moise
