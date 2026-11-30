-- Prove2me | Theorems.hex_83.hex_2b.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block05
-- name    : TaoFivePrimes.rh_batch01_height_moment_arithmetic_block05
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T18:16:43.671236+00:00
-- url     : https://prove2.me/theorems/832bd177-a13a-4cc0-9345-d3068640521c
-- title:
--   TaoFivePrimes.rh_batch01_height_moment_arithmetic_block05
-- statement:
--   Exact integer accuracy for26 normalized moment orders at512 gamma samples, indices2560 through3071. All values are checked against the full rational gamma algorithm, using32 separate16-sample kernel proofs. This arithmetic equality makes no analytic, zero-count or RH claim.
-- source:
--   Platt, Isolating some non-trivial zeros of zeta, DOI10.1090/mcom/3198. Ordinary rational arithmetic and factorial-normalized moments. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_97.hex_7d.Def_TaoFivePrimes_RHBatch01NormalizedMomentArithmetic
import Definitions.hex_e2.hex_00.Def_TaoFivePrimes_RHBatch01MomentValues05

theorem TaoFivePrimes.rh_batch01_height_moment_arithmetic_block05 :
  ∀ c : Nat, c < 32 → ∀ j : Nat, j < 16 → ∀ k : Nat, k < 26 →
  RHBatch01MomentArithmetic.moment (2560+c*16+j) (RHBatch01GammaArithmetic.compute (2560+c*16+j)) k =
  (((((((RHBatch01MomentValues05.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168, ((((((RHBatch01MomentValues05.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k+1)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168) := by sorry
