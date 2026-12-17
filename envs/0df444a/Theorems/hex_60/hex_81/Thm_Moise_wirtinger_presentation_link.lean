-- Prove2me | Theorems.hex_60.hex_81.Thm_Moise_wirtinger_presentation_link
-- name    : Moise.wirtinger_presentation_link
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:30:48.310023+00:00
-- url     : https://prove2.me/theorems/60817cc4-c810-5935-8963-dda0eba634cd
-- title:
--   Wirtinger Presentation of a Link Group (Theorem 15.4)
-- statement:
--   For any polygonal link $L \subset \mathbb{R}^3$ in general position and basepoint $p_0 \in \mathbb{R}^3 \setminus |L|$, there exists a link diagram $D$ whose crossing count equals the number of double points in the $xy$-projection of $L$ such that $\pi_1(\mathbb{R}^3 \setminus |L|, p_0) \cong \mathrm{WirtingerGroup}(D)$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 15, Theorem 15.4, pp. 109–110

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_56.hex_d2.Def_Moise_FundamentalGroupLinks

namespace Moise

theorem wirtinger_presentation_link (L : PolygonalLink) (hgp : L.InGeneralPosition)
    (p₀ : ↥(L.carrierᶜ)) :
    ∃ D : LinkDiagram,
      D.crossings.length = Nat.card {xy : EuclideanSpace ℝ (Fin 2) //
        ∃ p q : EuclideanSpace ℝ (Fin 3),
          p ∈ L.carrier ∧ q ∈ L.carrier ∧ p ≠ q ∧ xyProj p = xy ∧ xyProj q = xy} ∧
      Nonempty (FundamentalGroup (↥(L.carrierᶜ)) p₀ ≃* WirtingerGroup D) := by sorry

end Moise
