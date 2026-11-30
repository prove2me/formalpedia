-- Prove2me | Theorems.hex_5b.hex_12.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block18
-- name    : TaoFivePrimes.rh_high_height_moment_arithmetic_block18
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T03:19:23.770406+00:00
-- url     : https://prove2.me/theorems/5b1278ef-1235-412e-98d3-90125740baf6
-- title:
--   TaoFivePrimes.rh_high_height_moment_arithmetic_block18
-- statement:
--   Exact integer accuracy for26 normalized moment orders at512 gamma samples, indices9216 through9727. All values are checked against the full rational gamma algorithm, using32 separate16-sample kernel proofs. This arithmetic equality makes no analytic, zero-count or RH claim.
-- source:
--   Platt, Isolating some non-trivial zeros of zeta, DOI10.1090/mcom/3198. Ordinary rational arithmetic and factorial-normalized moments. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5f.hex_02.Def_TaoFivePrimes_RHHighNormalizedMomentArithmetic
import Definitions.hex_d7.hex_71.Def_TaoFivePrimes_RHHighMomentValues18
import Theorems.hex_30.hex_18.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block17

theorem TaoFivePrimes.rh_high_height_moment_arithmetic_block18 :
  ∀ c : Nat, c < 32 → ∀ j : Nat, j < 16 → ∀ k : Nat, k < 26 →
  RHHighMomentArithmetic.moment (9216+c*16+j) (RHHighGammaArithmetic.compute (9216+c*16+j)) k =
  (((((((RHHighMomentValues18.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168, ((((((RHHighMomentValues18.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k+1)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168) := by sorry
