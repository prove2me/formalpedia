-- Prove2me | Theorems.hex_90.hex_19.Thm_TrulySubcubicAPSP_Corollary_five_cache_apsp
-- name    : TrulySubcubicAPSP.Corollary_five_cache_apsp
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T08:21:06.812145+00:00
-- url     : https://prove2.me/theorems/901960bc-15ea-5eb9-bfb7-250c96bf7343
-- title:
--   Corollary cor:five-cache-apsp — partial-cache deterministic APSP in O(n^{2.993401})
-- statement:
--   Add a global partial cache of direct inner projections to the cyclic-factor construction, with $c=10.767898969$, $\theta=0.060343925615$, $\rho=0.066059242397$, $y=0.025749961$, $b=0.04337385$, $(R,S)=(100000,88618)$. Every runtime saving exceeds $0.006599$ with strict slack, giving integer all-edges Exact Triangle, min-plus product and APSP deterministically in $O(n^{2.993401})$. This improves on $2.993441$ by partitioning each residual query by its first cached positions.
-- source:
--   https://github.com/shreshth-s/thin-matrix-results/blob/8a21eaae81599913dba562727e03a9b48c36a5b9/outputs/exponent-improvement.tex, Corollary cor:five-cache-apsp

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Corollary_five_cache_apsp :
    TrulySubcubicAPSP.APSP.SolvedInTime 2.993401 := by
  sorry
