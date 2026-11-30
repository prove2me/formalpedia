-- Prove2me | Theorems.hex_60.hex_57.Thm_HKOT23_BHH_dyadic_seed_gap_budget
-- name    : HKOT23.BHH.dyadic_seed_gap_budget
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:09:38.418022+00:00
-- url     : https://prove2.me/theorems/6057d488-378b-5bd8-af42-b3d29b9256fb
-- title:
--   Logarithmic bit count for dyadic rounding
-- statement:
--   Let N be a positive natural number and g>0. Set s to the natural ceiling of log(4N/g)/log 2. Then 4N≤2^s g. This numerical budget ensures that rounding a distribution on N labels to s uniform bits contributes at most half of a gap g, when combined with the finite-average rounding estimate. It does not establish a quantum-expander gap.
-- source:
--   Supporting lemma developed for HKOT23 Appendix C (arXiv:2302.14066v2, pp. 39–40) and the BHH16 moment-operator construction (arXiv:1208.0692v4, Definition 1 and Eq. (3)). This auxiliary statement is derived in the formalization; it is not asserted to be a numbered theorem of either paper.

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.dyadic_seed_gap_budget (N : ℕ) (hN : 0 < N) (gap : ℝ) (hgap : 0 < gap) :
    let s := ⌈Real.log (4*(N:ℝ)/gap)/Real.log 2⌉₊
    4*(N:ℝ) ≤ ((2^s:ℕ):ℝ)*gap := by sorry
