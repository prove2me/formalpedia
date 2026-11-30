-- Prove2me | Theorems.hex_d1.hex_0d.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_right_block02
-- name    : TaoFivePrimes.rh_high_height_vertical_center_eval_right_block02
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T11:03:25.334447+00:00
-- url     : https://prove2.me/theorems/d10d87db-fcfa-4f3b-99cd-9b9a5a0b1cbc
-- title:
--   TaoFivePrimes.rh_high_height_vertical_center_eval_right_block02
-- statement:
--   Exact stable48-term integer Horner evaluation of8 vertical jet orders at theright points32..47, after80-bit rounding. Uses proposed combined center values; mathematical interpretation requires separate center packet and analytic error proofs. No sign, winding, count or RH assertion.
-- source:
--   Platt DOI10.1090/mcom/3198. Attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_17.hex_94.Def_TaoFivePrimes_RHHighVerticalCenterValuesRight
import Definitions.hex_5d.hex_d9.Def_TaoFivePrimes_RHHighVerticalJetsRight

theorem TaoFivePrimes.rh_high_height_vertical_center_eval_right_block02 :
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  let p:=RHHighVerticalCenter.evaluate RHHighVerticalCenterValuesRight.values (32+i) k
  (p.1/(2:Int)^48,p.2/(2:Int)^48))))=
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  RHHighContourCoefficientData.decode (((((RHHighVerticalJetsRight.rows)[(8*(32+i)+k)/512]?).getD [])[((8*(32+i)+k)%512)]?).getD 0)))) := by sorry
