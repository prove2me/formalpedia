-- Prove2me | Theorems.hex_75.hex_82.Thm_TrulySubcubicAPSP_MPS_apsp
-- name    : TrulySubcubicAPSP.MPS_apsp
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T02:33:51.998644+00:00
-- url     : https://prove2.me/theorems/75827415-40aa-5709-b6c4-211814864524
-- title:
--   Corollary m:apsp (integer) — APSP in n^{2.85429+o(1)}
-- statement:
--   For every positive rational delta there is a uniform deterministic word-RAM program solving exact APSP on directed $n$-vertex graphs with integer weights of absolute value at most $n^\kappa$ and no negative-weight closed walk within $O(n^{2.85429+\delta})$ steps. This is the fixed-delta rendering of Corollary m:apsp in the integer model, which carries the Theorem m:main rate to all-pairs shortest paths by zero loops and repeated squaring with a sentinel weight; at delta = 0.00001 it implies the mission goal O(n^2.8543).
-- source:
--   https://github.com/icekylinx/math-research/blob/main/preprints/min-plus-sparse-modular-listing/v1/source/main.tex, Corollary m:apsp, Theorem m:main

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.MPS_apsp :
    ∀ δ : Rat, 0 < δ → TrulySubcubicAPSP.APSP.SolvedInTime (2.85429 + δ) := by
  sorry

-- Theorem m:main, integer part, stated at the pinned fixed exponent of the paper
-- (macro bI = 2.8543).  This is the direct O(n^2.8543) form quoted in the abstract.
