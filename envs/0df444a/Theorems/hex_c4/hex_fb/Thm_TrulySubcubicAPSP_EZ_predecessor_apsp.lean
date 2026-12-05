-- Prove2me | Theorems.hex_c4.hex_fb.Thm_TrulySubcubicAPSP_EZ_predecessor_apsp
-- name    : TrulySubcubicAPSP.EZ_predecessor_apsp
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T08:35:30.280675+00:00
-- url     : https://prove2.me/theorems/c4fbd807-26e8-5a05-949b-bc2b323326f0
-- title:
--   EZ26 predecessor — deterministic real-weighted APSP in O(n^{2.9929729})
-- statement:
--   The predecessor bound quoted by the source from Essayag and Zabokritskiy, [EZ26, Theorem 1.1 and footnote 1]: deterministic APSP in $O(n^{2.9929729})$ time for real edge weights without negative cycles, improving the AV26 baseline $2.99942$ and the platform's $2.995561$. Stated here for integer-weighted APSP under the shared word-RAM specification; the source notes that the real-input algorithm is the starting point it improves.
-- source:
--   https://arxiv.org/abs/2611.17215v3, Theorem 1.1 and footnote 1; quoted in https://github.com/icekylinx/math-research/blob/f9dfaa55d8380f5b2b8a6fabb8e3eb9a32f31ae1/preprints/min-plus-matrix-multiplication/v1/source/main.tex, introduction

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.EZ_predecessor_apsp :
    TrulySubcubicAPSP.APSP.SolvedInTime 2.9929729 := by
  sorry
