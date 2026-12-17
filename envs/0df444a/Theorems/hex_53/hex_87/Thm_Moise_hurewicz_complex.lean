-- Prove2me | Theorems.hex_53.hex_87.Thm_Moise_hurewicz_complex
-- name    : Moise.hurewicz_complex
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:28:29.487925+00:00
-- url     : https://prove2.me/theorems/53870875-4c6e-541a-8d13-3236b8296e08
-- title:
--   Hurewicz Theorem for Euclidean Complexes (Theorem 14.8)
-- statement:
--   For any Euclidean complex $K$ with path-connected polyhedron $|K|$ and vertex $v_0 \in |K|$, the abelianization of $\pi_1(|K|, v_0)$ is isomorphic to $H_1(K, \mathbb{Z})$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 14, Theorem 14.8, p. 99

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_56.hex_d2.Def_Moise_FundamentalGroupLinks

namespace Moise

theorem hurewicz_complex {n : ℕ} (K : EuclideanComplex n)
    [PathConnectedSpace K.polyhedron] (v₀ : K.polyhedron) (hv₀ : v₀.1 ∈ K.vertices) :
    Nonempty (Abelianization (FundamentalGroup K.polyhedron v₀) ≃*
      Multiplicative (SimplicialH1 K)) := by sorry

end Moise
