-- Prove2me | Theorems.hex_52.hex_84.Thm_TrulySubcubicAPSP_TheoremC_minPlus
-- name    : TrulySubcubicAPSP.TheoremC_minPlus
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T07:29:48.568589+00:00
-- url     : https://prove2.me/theorems/5284cc78-eb1b-5447-b45c-3538d00e7464
-- title:
--   Theorem C — (min,+)-product in n^{2.99388+o(1)}
-- statement:
--   For every positive rational delta there is a uniform word-RAM program computing the exact $(\min,+)$-product of two $n\times n$ integer matrices with entries of absolute value at most $n^\kappa$ within $O(n^{2.99388+\delta})$ steps. This is the fixed-delta rendering of the $n^{3-\varepsilon\gamma+o(1)}$ bound of Corollary e:cor:C at $\varepsilon\gamma=0.00612$.
-- source:
--   https://github.com/Majdoddin/formal-math/blob/56c598548d70c7eed7d0e9082d148114cab50966/papers/thin-matrix-products-v2/main.tex, Theorem C, Corollary e:cor:C

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.TheoremC_minPlus :
    ∀ δ : Rat, 0 < δ → TrulySubcubicAPSP.MinPlusProduct.SolvedInTime (2.99388 + δ) := by
  sorry
