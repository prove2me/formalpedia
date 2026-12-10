-- Prove2me | Theorems.hex_8f.hex_ac.Thm_SymQStab_Nine_exteriorClaims
-- name    : SymQStab.Nine.exteriorClaims
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T00:24:55.011279+00:00
-- url     : https://prove2.me/theorems/8fac6ca4-c673-5b5b-a792-cfad48a52caf
-- title:
--   The exterior claims of the q = 9 proof
-- statement:
--   ## The exterior claims (Section 4.8)
--
--   If the strict $q = 9$ inequality holds throughout the interior interval $[3/20, 15/16]$, then it holds outside it as well, i.e. for $0 < \rho < 3/20$ and for $15/16 < \rho < 1$.
--
--   The manuscript discharges the exterior region with five claims: a small-correlation claim, a near-dictator claim, a low-level-one-weight claim, a high-correlation claim and a high-correlation tail claim, each guarded by finite Fourier hypotheses. These are the leaves that carry the computer-assisted content of the $q = 9$ proof on the exterior side.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.exteriorClaims :
    InteriorStrict → ExteriorStrict := by
  sorry
