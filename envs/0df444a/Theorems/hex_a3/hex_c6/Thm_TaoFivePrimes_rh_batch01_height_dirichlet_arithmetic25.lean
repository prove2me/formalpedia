-- Prove2me | Theorems.hex_a3.hex_c6.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic25
-- name    : TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic25
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T20:29:46.958747+00:00
-- url     : https://prove2.me/theorems/a3c6e4e6-ccfd-4b20-9a1e-d5bc140edd64
-- title:
--   TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic25
-- statement:
--   Exact finite arithmetic for Dirichlet terms38401 through39936. It checks the logarithm/phase/exp guards, a quantitative frequency-bin margin, bin<=928, and the proposed128-bit weight/offset/bin integers. No analytic accuracy or RH conclusion is assumed.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_27.hex_6f.Def_TaoFivePrimes_RHBatch01DirichletArithmetic
import Definitions.hex_9b.hex_3b.Def_TaoFivePrimes_RHBatch01DirichletValues25

theorem TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic25 :
  ∀ c : Nat, c < 96 → ∀ j : Nat, j < 16 →
  let n : Nat := 38401+16*c+j
  let v := RHBatch01DirichletArithmetic.compute n
  let p : Nat := (((RHBatch01DirichletValues25.rows[c/32]?).getD [])[16*(c%32)+j]?).getD 0
  RHBatch01DirichletArithmetic.guard n v=true ∧
  2*(RHBatch01DirichletArithmetic.delta n).natAbs+2^100≤RHBatch01LogData.D ∧ RHBatch01DirichletArithmetic.bin n≤928 ∧
  v.gammaRe=((p%2^160:Nat):Int)-2^159 ∧
  v.gammaIm=((p/2^160%2^160:Nat):Int)-2^159 ∧
  RHBatch01DirichletArithmetic.delta n=((p/(2^160)^2%2^160:Nat):Int)-2^159 ∧
  RHBatch01DirichletArithmetic.bin n=p/(2^160)^3 := by sorry
