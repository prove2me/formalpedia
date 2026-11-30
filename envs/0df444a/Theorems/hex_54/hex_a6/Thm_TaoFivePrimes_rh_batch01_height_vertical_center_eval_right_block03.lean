-- Prove2me | Theorems.hex_54.hex_a6.Thm_TaoFivePrimes_rh_batch01_height_vertical_center_eval_right_block03
-- name    : TaoFivePrimes.rh_batch01_height_vertical_center_eval_right_block03
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T23:33:41.165113+00:00
-- url     : https://prove2.me/theorems/54a6ce65-5c86-4d49-8abd-02a49107edcd
-- title:
--   TaoFivePrimes.rh_batch01_height_vertical_center_eval_right_block03
-- statement:
--   Exact stable48-term integer Horner evaluation of8 vertical jet orders at theright points48..63, after80-bit rounding. Uses proposed combined center values; mathematical interpretation requires separate center packet and analytic error proofs. No sign, winding, count or RH assertion.
-- source:
--   Platt DOI10.1090/mcom/3198. Attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_79.hex_d1.Def_TaoFivePrimes_RHBatch01VerticalCenterValuesRight
import Definitions.hex_03.hex_ad.Def_TaoFivePrimes_RHBatch01VerticalJetsRight

theorem TaoFivePrimes.rh_batch01_height_vertical_center_eval_right_block03 :
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  let p:=RHBatch01VerticalCenter.evaluate RHBatch01VerticalCenterValuesRight.values (48+i) k
  (p.1/(2:Int)^48,p.2/(2:Int)^48))))=
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  RHBatch01ContourCoefficientData.decode (((((RHBatch01VerticalJetsRight.rows)[(8*(48+i)+k)/512]?).getD [])[((8*(48+i)+k)%512)]?).getD 0)))) := by sorry
