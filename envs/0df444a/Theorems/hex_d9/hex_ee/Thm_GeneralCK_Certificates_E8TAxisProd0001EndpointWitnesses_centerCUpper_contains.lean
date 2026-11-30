-- Prove2me | Theorems.hex_d9.hex_ee.Thm_GeneralCK_Certificates_E8TAxisProd0001EndpointWitnesses_centerCUpper_contains
-- name    : GeneralCK.Certificates.E8TAxisProd0001EndpointWitnesses.centerCUpper_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T02:24:19.980979+00:00
-- url     : https://prove2.me/theorems/d9ee8c43-a725-4650-86b8-2f6606acdb7e
-- title:
--   E8 production cell 0001 center C: upper endpoint enclosure
-- statement:
--   For the upper endpoint a of the named padded inverse bracket, the saved exact dyadic interval encloses Y(a). Here $Y(a)=\frac{2}{\log 2}(a+rh/(q\ell))$, where $z=e^{-2a}$, $r=(1-z)/(1+z)$, $q=4z/(1+z)^2$, $\ell=a+\log(1+z)$ and $h=\log(1+z)+2az/(1+z)$.
-- source:
--   https://github.com/dpwoodru/general-courtade-kumar-lean/releases/tag/v1.0

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Definitions.hex_9c.hex_67.Def_GeneralCK_E8_Prod0001_inputs
import Definitions.hex_d4.hex_4d.Def_GeneralCK_E8_interval_checkers
import Definitions.hex_7f.hex_4f.Def_GeneralCK_E8_semantic_core
import Definitions.hex_16.hex_5f.Def_GeneralCK_E8_Prod0001_endpoint_data

open GeneralCK GeneralCK.Certificates
open Set DyadicInterval E8TAxisStableInterval E8TAxisStableScalar
open E8TAxisFirstCellInverseCoverage E8TAxisProd0001Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open GeneralCK.Certificates.E8TAxisProd0001EndpointWitnesses

theorem GeneralCK.Certificates.E8TAxisProd0001EndpointWitnesses.centerCUpper_contains :
    centerCUpperYBox.Contains (Y (upper E8TAxisProd0001PaddedInputs.centerCInput.alpha)) := by sorry
