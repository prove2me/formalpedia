-- Prove2me | Theorems.hex_d8.hex_a6.Thm_SymQStab_Nine_slab01
-- name    : SymQStab.Nine.slab01
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T00:24:51.594684+00:00
-- url     : https://prove2.me/theorems/d8a6dfa3-1a36-5e26-bea7-1fcef4ee4cd5
-- title:
--   Interior slab 01: strict q = 9 stability on [1 / 4, 17 / 50]
-- statement:
--   ## Interior slab 01 of the $q = 9$ cover
--
--   For every $n \ge 0$, every balanced monotone Boolean non-dictator $g : \{-1,1\}^n \to \{-1,1\}$ and every $\rho$ with $1 / 4 \le \rho \le 17 / 50$,
--
--   $\mathbb{E}\!\left[F_9(T_\rho g)\right] < F_9(\rho).$
--
--   This is slab 01 of the $37$-slab interior partition of the manuscript's Section 4.11, the interval $[1 / 4, 17 / 50]$. The manuscript discharges each slab through the elliptic-cone two-point subsolution (Section 4.10) together with the Fourier and Khintchine engines and the spectral and chaos cuts (Section 4.9), all of it inside the Lean 4 formalisation.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.slab01 :
    MonotoneSlabStrict (1 / 4) (17 / 50) := by
  sorry
