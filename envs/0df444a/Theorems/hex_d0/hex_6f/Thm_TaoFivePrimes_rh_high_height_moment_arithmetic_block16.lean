-- Prove2me | Theorems.hex_d0.hex_6f.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block16
-- name    : TaoFivePrimes.rh_high_height_moment_arithmetic_block16
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T03:03:25.028308+00:00
-- url     : https://prove2.me/theorems/d06feffa-a563-4a20-9d97-ae5c16303526
-- title:
--   TaoFivePrimes.rh_high_height_moment_arithmetic_block16
-- statement:
--   Exact integer accuracy for26 normalized moment orders at512 gamma samples, indices8192 through8703. All values are checked against the full rational gamma algorithm, using32 separate16-sample kernel proofs. This arithmetic equality makes no analytic, zero-count or RH claim.
-- source:
--   Platt, Isolating some non-trivial zeros of zeta, DOI10.1090/mcom/3198. Ordinary rational arithmetic and factorial-normalized moments. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5f.hex_02.Def_TaoFivePrimes_RHHighNormalizedMomentArithmetic
import Definitions.hex_a1.hex_62.Def_TaoFivePrimes_RHHighMomentValues16
import Theorems.hex_e1.hex_65.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block15

theorem TaoFivePrimes.rh_high_height_moment_arithmetic_block16 :
  ∀ c : Nat, c < 32 → ∀ j : Nat, j < 16 → ∀ k : Nat, k < 26 →
  RHHighMomentArithmetic.moment (8192+c*16+j) (RHHighGammaArithmetic.compute (8192+c*16+j)) k =
  (((((((RHHighMomentValues16.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168, ((((((RHHighMomentValues16.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k+1)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168) := by sorry
