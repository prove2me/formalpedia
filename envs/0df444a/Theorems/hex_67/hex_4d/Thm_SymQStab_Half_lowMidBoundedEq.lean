-- Prove2me | Theorems.hex_67.hex_4d.Thm_SymQStab_Half_lowMidBoundedEq
-- name    : SymQStab.Half.lowMidBoundedEq
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:51.318033+00:00
-- url     : https://prove2.me/theorems/674d4256-c1f6-54ab-8444-199e25b1056e
-- title:
--   Equality only for dictators on |rho| <= R_*
-- statement:
--   ## Equality in the moderate-to-high regime (Sections 4.2–4.4)
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$ and every $\rho$ with $0 < |\rho| \le R_*$, the equality $\Delta_\rho(f) = 0$ holds **if and only if** $f$ is a dictator or an anti-dictator.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.lowMidBoundedEq :
    HalfOrderOldEquality := by
  sorry
