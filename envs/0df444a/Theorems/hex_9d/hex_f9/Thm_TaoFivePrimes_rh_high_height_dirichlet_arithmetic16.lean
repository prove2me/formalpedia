-- Prove2me | Theorems.hex_9d.hex_f9.Thm_TaoFivePrimes_rh_high_height_dirichlet_arithmetic16
-- name    : TaoFivePrimes.rh_high_height_dirichlet_arithmetic16
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T03:42:42.05611+00:00
-- url     : https://prove2.me/theorems/9df9b4f6-9c49-43f0-bdfe-70dc82995936
-- title:
--   TaoFivePrimes.rh_high_height_dirichlet_arithmetic16
-- statement:
--   Exact finite arithmetic for Dirichlet terms24577 through26112. It checks the logarithm/phase/exp guards, a quantitative frequency-bin margin, bin<=928, and the proposed128-bit weight/offset/bin integers. No analytic accuracy or RH conclusion is assumed.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_21.Def_TaoFivePrimes_RHHighDirichletArithmetic
import Definitions.hex_b4.hex_54.Def_TaoFivePrimes_RHHighDirichletValues16

theorem TaoFivePrimes.rh_high_height_dirichlet_arithmetic16 :
  ∀ c : Nat, c < 96 → ∀ j : Nat, j < 16 →
  let n : Nat := 24577+16*c+j
  let v := RHHighDirichletArithmetic.compute n
  let p : Nat := (((RHHighDirichletValues16.rows[c/32]?).getD [])[16*(c%32)+j]?).getD 0
  RHHighDirichletArithmetic.guard n v=true ∧
  2*(RHHighDirichletArithmetic.delta n).natAbs+2^100≤RHHighLogData.D ∧ RHHighDirichletArithmetic.bin n≤928 ∧
  v.gammaRe=((p%2^160:Nat):Int)-2^159 ∧
  v.gammaIm=((p/2^160%2^160:Nat):Int)-2^159 ∧
  RHHighDirichletArithmetic.delta n=((p/(2^160)^2%2^160:Nat):Int)-2^159 ∧
  RHHighDirichletArithmetic.bin n=p/(2^160)^3 := by sorry
