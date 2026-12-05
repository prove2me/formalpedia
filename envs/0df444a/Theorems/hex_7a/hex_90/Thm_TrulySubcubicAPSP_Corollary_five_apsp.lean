-- Prove2me | Theorems.hex_7a.hex_90.Thm_TrulySubcubicAPSP_Corollary_five_apsp
-- name    : TrulySubcubicAPSP.Corollary_five_apsp
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T08:20:36.06499+00:00
-- url     : https://prove2.me/theorems/7a90a935-4528-5df2-a639-5915aaeb455f
-- title:
--   Corollary cor:five-apsp — five-term deterministic APSP in O(n^{2.993676})
-- statement:
--   Using Majdoddin's five-term squared embedding with fixed-profile slots and composite incidence certification, integer all-edges Exact Triangle, min-plus product and APSP without negative cycles are solved deterministically in $O(n^{2.993676})$ time for polynomially bounded integer weights. This is the first five-term deterministic step below the two proved platform baselines $2.99942$ and $2.995561$, and the starting point of the source paper's chain of exponent refinements.
-- source:
--   https://github.com/shreshth-s/thin-matrix-results/blob/8a21eaae81599913dba562727e03a9b48c36a5b9/outputs/exponent-improvement.tex, Corollary cor:five-apsp

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Corollary_five_apsp :
    TrulySubcubicAPSP.APSP.SolvedInTime 2.993676 := by
  sorry
