-- Prove2me | Theorems.hex_db.hex_35.Thm_Pr73ProfileReal_real_characteristic_lt_one
-- name    : Pr73ProfileReal.real_characteristic_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:10.688206+00:00
-- url     : https://prove2.me/theorems/db35ba0e-d9ef-4dd2-b4d4-da870ad67d55
-- title:
--   Pr73ProfileReal: Real characteristic lt one
-- statement:
--   Real analytic contraction inequalities derived from the pinned PR73 rational profile. These results retain their stated hypotheses and do not establish the complete fixed-tape multiplication algorithm.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/machine-transfer-verification/full-transfer/latest-analytic/Pr73ProfileReal.lean#L55-L70). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original authorship and assistance credits are retained in the upstream NOTICE and package documentation. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/machine-transfer-verification/full-transfer/latest-analytic/Pr73ProfileReal.lean#L55-L70 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Definitions.hex_15.hex_8f.Def_Pr73ProfileCertificate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_94.Def_Pr73ProfileReal
set_option autoImplicit true
open Pr73ProfileReal
open AnalyticEnclosures Pr73ProfileCertificate

theorem Pr73ProfileReal.real_characteristic_lt_one : exponentialCharacteristic < 1 := by sorry
