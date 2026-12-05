-- Prove2me | Theorems.hex_94.hex_b0.Thm_TrulySubcubicAPSP_Corollary_aligned_cache_exactTriangle
-- name    : TrulySubcubicAPSP.Corollary_aligned_cache_exactTriangle
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T08:21:19.846605+00:00
-- url     : https://prove2.me/theorems/94b04c22-a209-5ea7-bf33-a730560978d2
-- title:
--   Corollary cor:aligned-cache-apsp — Exact Triangle in O(n^{2.99294792})
-- statement:
--   Re-embed the inputs with unnormalized Walsh transforms under a new five-term identity whose private kernel is $(-x_1-x_2)(2s)$ and inner kernel is $2p_1s+p_2w$, and add a two-sided shared-factor polynomial cache with $Q=2H(\theta)/\ln 4$ and $E=T+Q$. At $c=10.66550171$, $\theta=0.06529782140$, $b=0.04604634600$, $(R,S)=(10^9,768979045)$, the 47-inequality certificate gives every runtime saving above $0.00705208$ with slack, so integer all-edges Exact Triangle runs deterministically in $O(n^{2.99294792})$ for polynomially bounded integer weights.
-- source:
--   https://github.com/shreshth-s/thin-matrix-results/blob/8a21eaae81599913dba562727e03a9b48c36a5b9/outputs/exponent-improvement.tex, Corollary cor:aligned-cache-apsp and Lemma lem:aligned-walsh-embedding

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Corollary_aligned_cache_exactTriangle :
    TrulySubcubicAPSP.ExactTriangle.SolvedInTime 2.99294792 := by
  sorry
