-- Prove2me | Theorems.hex_7c.hex_e5.Thm_TrulySubcubicAPSP_TheoremMain_minPlus
-- name    : TrulySubcubicAPSP.TheoremMain_minPlus
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T08:36:22.172686+00:00
-- url     : https://prove2.me/theorems/7ce553ae-00be-55d6-b166-5d0d57877505
-- title:
--   Theorem thm:main — exact min-plus product in O(n^{2.991627})
-- statement:
--   The main theorem of the source: an exact $(\min,+)$-product algorithm in deterministic $O(n^{2.991627})$ time, with $\delta=3-2.991627=0.008373$. It uses a common candidate set with a certified rank bound, reduces score comparisons to ordinary integer products, batches high-degree contributions, and applies a deterministic group cover. The source proves it for real entries in a model charging real arithmetic at unit cost and integer/memory work at bit cost; this item states the integer word-RAM restriction, returning an attaining inner index for each output. The APSP corollary of the same exponent is the mission goal.
-- source:
--   https://github.com/icekylinx/math-research/blob/f9dfaa55d8380f5b2b8a6fabb8e3eb9a32f31ae1/preprints/min-plus-matrix-multiplication/v1/source/main.tex, Theorem thm:main and Corollary [All-pairs shortest paths]

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.TheoremMain_minPlus :
    TrulySubcubicAPSP.MinPlusProduct.SolvedInTime 2.991627 := by
  sorry
