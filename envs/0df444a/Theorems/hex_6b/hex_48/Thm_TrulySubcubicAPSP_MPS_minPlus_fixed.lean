-- Prove2me | Theorems.hex_6b.hex_48.Thm_TrulySubcubicAPSP_MPS_minPlus_fixed
-- name    : TrulySubcubicAPSP.MPS_minPlus_fixed
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T02:35:40.023261+00:00
-- url     : https://prove2.me/theorems/6b487274-4d95-5701-9f1c-fed8d60b8cda
-- title:
--   Theorem m:main (integer) — fixed exponent O(n^{2.8543})
-- statement:
--   There is a uniform deterministic word-RAM program computing the exact $(\min,+)$-product of two $n\times n$ integer matrices with a minimizing index for every entry, for entries of absolute value at most $n^\kappa$, within $O(n^{2.8543})$ steps. This is the pinned fixed-exponent form of the integer row of Theorem m:main (macro $\mathbf{b}_I=2.8543$), obtained from the rate $\sigma=2.85429$ at slack $0.00001$.
-- source:
--   https://github.com/icekylinx/math-research/blob/main/preprints/min-plus-sparse-modular-listing/v1/source/main.tex, Theorem m:main (integer row), Abstract

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.MPS_minPlus_fixed :
    TrulySubcubicAPSP.MinPlusProduct.SolvedInTime 2.8543 := by
  sorry
