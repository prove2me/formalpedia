-- Prove2me | Theorems.hex_89.hex_8a.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block28
-- name    : TaoFivePrimes.rh_batch01_height_moment_arithmetic_block28
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T21:23:50.648031+00:00
-- url     : https://prove2.me/theorems/898af370-6b87-460e-a3cc-9632213cded3
-- title:
--   TaoFivePrimes.rh_batch01_height_moment_arithmetic_block28
-- statement:
--   Exact integer accuracy for26 normalized moment orders at512 gamma samples, indices14336 through14847. All values are checked against the full rational gamma algorithm, using32 separate16-sample kernel proofs. This arithmetic equality makes no analytic, zero-count or RH claim.
-- source:
--   Platt, Isolating some non-trivial zeros of zeta, DOI10.1090/mcom/3198. Ordinary rational arithmetic and factorial-normalized moments. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_97.hex_7d.Def_TaoFivePrimes_RHBatch01NormalizedMomentArithmetic
import Definitions.hex_38.hex_bd.Def_TaoFivePrimes_RHBatch01MomentValues28

theorem TaoFivePrimes.rh_batch01_height_moment_arithmetic_block28 :
  ∀ c : Nat, c < 32 → ∀ j : Nat, j < 16 → ∀ k : Nat, k < 26 →
  RHBatch01MomentArithmetic.moment (14336+c*16+j) (RHBatch01GammaArithmetic.compute (14336+c*16+j)) k =
  (((((((RHBatch01MomentValues28.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168, ((((((RHBatch01MomentValues28.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k+1)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168) := by sorry
