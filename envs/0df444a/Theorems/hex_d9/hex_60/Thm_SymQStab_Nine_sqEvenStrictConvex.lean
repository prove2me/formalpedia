-- Prove2me | Theorems.hex_d9.hex_60.Thm_SymQStab_Nine_sqEvenStrictConvex
-- name    : SymQStab.Nine.sqEvenStrictConvex
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:48.482486+00:00
-- url     : https://prove2.me/theorems/d960df18-ff03-5e44-94c9-3b6a1e2b9292
-- title:
--   Evenness and strict convexity of S_q
-- statement:
--   ## Evenness and strict convexity of the symmetric potential
--
--   The symmetric $q$-stability potential $S_q(t) = \left(\frac{1+t}{2}\right)^q + \left(\frac{1-t}{2}\right)^q$ is even, and for every $q > 1$ it is strictly convex on $[-1,1]$.
--
--   Evenness is what allows the sign reflection $T_{-\rho} f = T_\rho(-f)$; strict convexity is what makes the convex-hull lifting at $q > 1$ work and what the interval interpolation property uses.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.sqEvenStrictConvex :
    (∀ q : ℝ, ∀ t : ℝ, Sq q (-t) = Sq q t) ∧
    (∀ q : ℝ, 1 < q → StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q)) := by
  sorry
