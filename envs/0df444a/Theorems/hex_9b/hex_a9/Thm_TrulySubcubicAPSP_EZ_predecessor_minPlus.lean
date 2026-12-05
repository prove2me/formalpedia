-- Prove2me | Theorems.hex_9b.hex_a9.Thm_TrulySubcubicAPSP_EZ_predecessor_minPlus
-- name    : TrulySubcubicAPSP.EZ_predecessor_minPlus
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T08:35:45.418165+00:00
-- url     : https://prove2.me/theorems/9ba9065e-0562-43bc-91e5-f551f63a5fa7
-- title:
--   EZ26 predecessor — deterministic min-plus product in O(n^{2.9929729})
-- statement:
--   The exact $(\min,+)$-product of two $n\times n$ real matrices in deterministic $O(n^{2.9929729})$ time, the min-plus counterpart of [EZ26, Theorem 1.1], which the source improves to $2.991627$ in Theorem thm:main. Stated here for integer matrices under the shared word-RAM specification, with each output an attained minimum $C_{ij}=\min_k(A_{ik}+B_{kj})$.
-- source:
--   https://arxiv.org/abs/2611.17215v3, Theorem 1.1; quoted in https://github.com/icekylinx/math-research/blob/f9dfaa55d8380f5b2b8a6fabb8e3eb9a32f31ae1/preprints/min-plus-matrix-multiplication/v1/source/main.tex

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.EZ_predecessor_minPlus :
    TrulySubcubicAPSP.MinPlusProduct.SolvedInTime 2.9929729 := by
  sorry
