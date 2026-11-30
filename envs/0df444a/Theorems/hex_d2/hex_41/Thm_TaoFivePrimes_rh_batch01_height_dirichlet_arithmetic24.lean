-- Prove2me | Theorems.hex_d2.hex_41.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic24
-- name    : TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic24
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T20:18:26.752311+00:00
-- url     : https://prove2.me/theorems/d241aa9c-6a6b-439e-a8c3-b1d4436e6ee1
-- title:
--   TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic24
-- statement:
--   Exact finite arithmetic for Dirichlet terms36865 through38400. It checks the logarithm/phase/exp guards, a quantitative frequency-bin margin, bin<=928, and the proposed128-bit weight/offset/bin integers. No analytic accuracy or RH conclusion is assumed.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_27.hex_6f.Def_TaoFivePrimes_RHBatch01DirichletArithmetic
import Definitions.hex_ae.hex_f3.Def_TaoFivePrimes_RHBatch01DirichletValues24

theorem TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic24 :
  ∀ c : Nat, c < 96 → ∀ j : Nat, j < 16 →
  let n : Nat := 36865+16*c+j
  let v := RHBatch01DirichletArithmetic.compute n
  let p : Nat := (((RHBatch01DirichletValues24.rows[c/32]?).getD [])[16*(c%32)+j]?).getD 0
  RHBatch01DirichletArithmetic.guard n v=true ∧
  2*(RHBatch01DirichletArithmetic.delta n).natAbs+2^100≤RHBatch01LogData.D ∧ RHBatch01DirichletArithmetic.bin n≤928 ∧
  v.gammaRe=((p%2^160:Nat):Int)-2^159 ∧
  v.gammaIm=((p/2^160%2^160:Nat):Int)-2^159 ∧
  RHBatch01DirichletArithmetic.delta n=((p/(2^160)^2%2^160:Nat):Int)-2^159 ∧
  RHBatch01DirichletArithmetic.bin n=p/(2^160)^3 := by sorry
