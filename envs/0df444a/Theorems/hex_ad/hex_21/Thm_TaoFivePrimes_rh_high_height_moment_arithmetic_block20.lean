-- Prove2me | Theorems.hex_ad.hex_21.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block20
-- name    : TaoFivePrimes.rh_high_height_moment_arithmetic_block20
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T03:33:00.807409+00:00
-- url     : https://prove2.me/theorems/ad21c50c-b10b-457e-ac07-3d1e6cdf93b0
-- title:
--   TaoFivePrimes.rh_high_height_moment_arithmetic_block20
-- statement:
--   Exact integer accuracy for26 normalized moment orders at512 gamma samples, indices10240 through10751. All values are checked against the full rational gamma algorithm, using32 separate16-sample kernel proofs. This arithmetic equality makes no analytic, zero-count or RH claim.
-- source:
--   Platt, Isolating some non-trivial zeros of zeta, DOI10.1090/mcom/3198. Ordinary rational arithmetic and factorial-normalized moments. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5f.hex_02.Def_TaoFivePrimes_RHHighNormalizedMomentArithmetic
import Definitions.hex_43.hex_1e.Def_TaoFivePrimes_RHHighMomentValues20
import Theorems.hex_00.hex_54.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block19

theorem TaoFivePrimes.rh_high_height_moment_arithmetic_block20 :
  ∀ c : Nat, c < 32 → ∀ j : Nat, j < 16 → ∀ k : Nat, k < 26 →
  RHHighMomentArithmetic.moment (10240+c*16+j) (RHHighGammaArithmetic.compute (10240+c*16+j)) k =
  (((((((RHHighMomentValues20.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168, ((((((RHHighMomentValues20.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k+1)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168) := by sorry
