-- Prove2me | Theorems.hex_bd.hex_32.Thm_KumthekarGasarch2026_powers
-- name    : KumthekarGasarch2026.powers
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:02:49.336185+00:00
-- url     : https://prove2.me/theorems/bd32ec39-064e-53ca-bdfe-77dd8b6d6166
-- title:
--   Section 5.1: R_2(x - y = a z^d)
-- statement:
--   For $a\ge2$ and $d\ge2$: $R_2(x-y=az^d)=a(a+1)^d+a\,2^d+1$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 p. 11, Section 5.1

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem powers (a d : ℕ) (ha : 2 ≤ a) (hd : 2 ≤ d) :
    rado2 a (fun z => z ^ d) = a * (a + 1) ^ d + a * 2 ^ d + 1 := by sorry
end KumthekarGasarch2026
