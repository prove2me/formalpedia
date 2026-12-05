-- Prove2me | Theorems.hex_6d.hex_fc.Thm_TrulySubcubicAPSP_TheoremC_exactTriangle
-- name    : TrulySubcubicAPSP.TheoremC_exactTriangle
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T07:29:35.664389+00:00
-- url     : https://prove2.me/theorems/6dfccdaa-1a9e-54f7-b7a1-e949561a8a76
-- title:
--   Theorem C — Exact Triangle in n^{2.99388+o(1)}
-- statement:
--   For every positive rational delta there is a uniform word-RAM program solving Exact Triangle (and, by Theorem e:thm:B, its all-edges version) on $n$ vertices per part, with integer weights of absolute value at most $n^\kappa$, within $O(n^{2.99388+\delta})$ steps. This is the fixed-delta rendering of $n^{3-\varepsilon\gamma+o(1)}$ from Theorem C and Corollaries e:cor:uniform/e:cor:C, specialized to the certified saving $\varepsilon\gamma=0.00612$.
-- source:
--   https://github.com/Majdoddin/formal-math/blob/56c598548d70c7eed7d0e9082d148114cab50966/papers/thin-matrix-products-v2/main.tex, Theorem C, Theorems e:thm:A and e:thm:B, Corollary e:cor:uniform

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.TheoremC_exactTriangle :
    ∀ δ : Rat, 0 < δ → TrulySubcubicAPSP.ExactTriangle.SolvedInTime (2.99388 + δ) := by
  sorry
