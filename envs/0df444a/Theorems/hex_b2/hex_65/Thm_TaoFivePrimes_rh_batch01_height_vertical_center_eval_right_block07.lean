-- Prove2me | Theorems.hex_b2.hex_65.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_right_block07
-- name    : TaoFivePrimes.rh_batch01_height_vertical_center_eval_right_block07
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T12:58:05.408522+00:00
-- url     : https://prove2.me/theorems/b265e9e6-752e-49ac-b515-96ea03cebff3
-- title:
--   TaoFivePrimes.rh_batch01_height_vertical_center_eval_right_block07
-- statement:
--   Exact stable48-term integer Horner evaluation of8 vertical jet orders at theright points112..127, after80-bit rounding. Uses proposed combined center values; mathematical interpretation requires separate center packet and analytic error proofs. No sign, winding, count or RH assertion.
-- source:
--   Platt DOI10.1090/mcom/3198. Attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_79.hex_d1.Def_TaoFivePrimes_RHBatch01VerticalCenterValuesRight
import Definitions.hex_03.hex_ad.Def_TaoFivePrimes_RHBatch01VerticalJetsRight

theorem TaoFivePrimes.rh_batch01_height_vertical_center_eval_right_block07 :
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  let p:=RHBatch01VerticalCenter.evaluate RHBatch01VerticalCenterValuesRight.values (112+i) k
  (p.1/(2:Int)^48,p.2/(2:Int)^48))))=
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  RHBatch01ContourCoefficientData.decode (((((RHBatch01VerticalJetsRight.rows)[(8*(112+i)+k)/512]?).getD [])[((8*(112+i)+k)%512)]?).getD 0)))) := by sorry
