-- Prove2me | Theorems.hex_65.hex_b8.Thm_SymQStab_Half_regime1
-- name    : SymQStab.Half.regime1
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:51.712323+00:00
-- url     : https://prove2.me/theorems/65b83ba0-8d75-50c7-96b6-d008f5d75cf9
-- title:
--   Regime I: the half-order inequality for |rho| <= 1/4
-- statement:
--   ## Regime I: the low-correlation regime $0 < |\rho| \le 1/4$ (Section 4.2)
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$ and every $\rho$ with $|\rho| \le 1/4$,
--
--   $0 \le \Delta_\rho(f) = \mathbb{E}[D(T_\rho f)] - D(|\rho|).$
--
--   Here $D$ is smooth near $1/2$, so the whole quantity is governed by low-degree Fourier moments. A non-dictator leaves positive Fourier weight above degree one, and $T_\rho$ damps that weight by $\rho^4$ instead of $\rho^2$, which is what produces the gain; the technical work is controlling the higher even moments, split into a bulk regime where Bonami hypercontractivity suffices and a near-dictator regime where a global quadratic lower bound is used instead.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.regime1 :
    HalfOrderQuarter := by
  sorry
