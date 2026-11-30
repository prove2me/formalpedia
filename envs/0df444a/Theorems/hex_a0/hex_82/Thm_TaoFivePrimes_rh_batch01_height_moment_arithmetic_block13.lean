-- Prove2me | Theorems.hex_a0.hex_82.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block13
-- name    : TaoFivePrimes.rh_batch01_height_moment_arithmetic_block13
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T19:01:36.378977+00:00
-- url     : https://prove2.me/theorems/a082bc54-71eb-4872-adc9-950d3d082fbe
-- title:
--   TaoFivePrimes.rh_batch01_height_moment_arithmetic_block13
-- statement:
--   Exact integer accuracy for26 normalized moment orders at512 gamma samples, indices6656 through7167. All values are checked against the full rational gamma algorithm, using32 separate16-sample kernel proofs. This arithmetic equality makes no analytic, zero-count or RH claim.
-- source:
--   Platt, Isolating some non-trivial zeros of zeta, DOI10.1090/mcom/3198. Ordinary rational arithmetic and factorial-normalized moments. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_97.hex_7d.Def_TaoFivePrimes_RHBatch01NormalizedMomentArithmetic
import Definitions.hex_76.hex_ed.Def_TaoFivePrimes_RHBatch01MomentValues13

theorem TaoFivePrimes.rh_batch01_height_moment_arithmetic_block13 :
  ∀ c : Nat, c < 32 → ∀ j : Nat, j < 16 → ∀ k : Nat, k < 26 →
  RHBatch01MomentArithmetic.moment (6656+c*16+j) (RHBatch01GammaArithmetic.compute (6656+c*16+j)) k =
  (((((((RHBatch01MomentValues13.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168, ((((((RHBatch01MomentValues13.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k+1)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168) := by sorry
