-- Prove2me | Theorems.hex_7c.hex_84.Thm_Moise_pl_path_approx_open_r3
-- name    : Moise.pl_path_approx_open_r3
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:25:52.270512+00:00
-- url     : https://prove2.me/theorems/7c84c380-7391-58bb-a0b8-448d186293d9
-- title:
--   PL Approximation of Closed Paths in Open Sets of R^3 (Theorem 14.6)
-- statement:
--   For any open set $U \subseteq \mathbb{R}^3$, basepoint $p_0 \in U$, and closed path $p$ in $U$ based at $p_0$, there exists a PL closed path $p'$ in $U$ based at $p_0$ that is path-homotopic to $p$ in $U$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 14, Theorem 14.6, p. 99

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_56.hex_d2.Def_Moise_FundamentalGroupLinks

namespace Moise

theorem pl_path_approx_open_r3 (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (p₀ : U) (p : Path p₀ p₀) :
    ∃ p' : Path p₀ p₀, IsPLPathIn p' ∧ Path.Homotopic p p' := by sorry

end Moise
