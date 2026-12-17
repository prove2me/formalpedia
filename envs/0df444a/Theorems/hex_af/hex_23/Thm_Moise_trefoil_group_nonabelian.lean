-- Prove2me | Theorems.hex_af.hex_23.Thm_Moise_trefoil_group_nonabelian
-- name    : Moise.trefoil_group_nonabelian
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T05:27:38.868476+00:00
-- url     : https://prove2.me/theorems/af23c5da-b08d-5649-88c3-216ff4d3b439
-- title:
--   Non-Commutativity of the Trefoil Knot Group (Theorem 16.6)
-- statement:
--   There exists a polygonal knot $K \subset \mathbb{R}^3$ (the trefoil knot) whose complement fundamental group $\pi_1(\mathbb{R}^3 \setminus |K|, p_0)$ is non-commutative.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 16, Theorem 16.6, pp. 114–115

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_56.hex_d2.Def_Moise_FundamentalGroupLinks

namespace Moise

theorem trefoil_group_nonabelian :
    ∃ (K : PolygonalLink) (p₀ : ↥(K.carrierᶜ)),
      K.components.length = 1 ∧
      ∃ a b : FundamentalGroup (↥(K.carrierᶜ)) p₀, a * b ≠ b * a := by sorry

end Moise
