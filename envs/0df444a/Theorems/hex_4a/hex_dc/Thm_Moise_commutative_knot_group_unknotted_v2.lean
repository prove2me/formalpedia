-- Prove2me | Theorems.hex_4a.hex_dc.Thm_Moise_commutative_knot_group_unknotted_v2
-- name    : Moise.commutative_knot_group_unknotted_v2
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T14:38:38.559956+00:00
-- url     : https://prove2.me/theorems/4adc73ff-e710-5587-bc30-9fd43356c127
-- title:
--   Knots with Commutative Group Are Unknotted (Theorem 28.16)
-- statement:
--   If $J \subset \mathbb{R}^3$ is a polygonal knot such that $\pi_1(\mathbb{R}^3 \setminus J)$ is commutative, then $J$ bounds a polyhedral $2$-cell (i.e., $J$ is unknotted).
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 28, Theorem 28.16, p. 206

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_32.hex_06.Def_Moise_FundamentalGroupLinks_v2

namespace Moise

theorem commutative_knot_group_unknotted_v2 (J : PolygonalLink) (hJ : J.components.length = 1)
    (p₀ : ↥(J.carrierᶜ))
    (hcomm : ∀ a b : FundamentalGroup (↥(J.carrierᶜ)) p₀, a * b = b * a) :
    ∃ (Δ : EuclideanComplex 3),
      Δ.IsFinite ∧ IsCombinatorialCell 2 Δ ∧
      Subtype.val '' {y : Δ.polyhedron | y.1 ∈ ⋃ τ ∈ combinatorialBoundary 2 Δ, τ.carrier} =
        J.carrier := by sorry

end Moise
