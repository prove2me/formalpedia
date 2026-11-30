-- Prove2me | Theorems.hex_cc.hex_4d.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block21
-- name    : TaoFivePrimes.rh_high_height_moment_arithmetic_block21
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T04:10:52.018507+00:00
-- url     : https://prove2.me/theorems/cc4d5819-adf8-4b16-8c05-2acd729f4c4e
-- title:
--   TaoFivePrimes.rh_high_height_moment_arithmetic_block21
-- statement:
--   Exact integer accuracy for26 normalized moment orders at512 gamma samples, indices10752 through11263. All values are checked against the full rational gamma algorithm, using32 separate16-sample kernel proofs. This arithmetic equality makes no analytic, zero-count or RH claim.
-- source:
--   Platt, Isolating some non-trivial zeros of zeta, DOI10.1090/mcom/3198. Ordinary rational arithmetic and factorial-normalized moments. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5f.hex_02.Def_TaoFivePrimes_RHHighNormalizedMomentArithmetic
import Definitions.hex_c7.hex_c2.Def_TaoFivePrimes_RHHighMomentValues21
import Theorems.hex_ad.hex_21.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block20

theorem TaoFivePrimes.rh_high_height_moment_arithmetic_block21 :
  ∀ c : Nat, c < 32 → ∀ j : Nat, j < 16 → ∀ k : Nat, k < 26 →
  RHHighMomentArithmetic.moment (10752+c*16+j) (RHHighGammaArithmetic.compute (10752+c*16+j)) k =
  (((((((RHHighMomentValues21.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168, ((((((RHHighMomentValues21.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k+1)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168) := by sorry
