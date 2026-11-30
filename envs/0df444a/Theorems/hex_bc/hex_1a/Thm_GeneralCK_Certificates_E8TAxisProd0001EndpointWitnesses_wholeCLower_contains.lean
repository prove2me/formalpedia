-- Prove2me | Theorems.hex_bc.hex_1a.Thm_GeneralCK_Certificates_E8TAxisProd0001EndpointWitnesses_wholeCLower_contains
-- name    : GeneralCK.Certificates.E8TAxisProd0001EndpointWitnesses.wholeCLower_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T02:24:47.891029+00:00
-- url     : https://prove2.me/theorems/bc1a8f8f-8fee-4fb4-88c2-a67f9590f4eb
-- title:
--   E8 production cell 0001 whole-cell C: lower endpoint enclosure
-- statement:
--   For the lower endpoint a of the named padded inverse bracket, the saved exact dyadic interval encloses Y(a). Here $Y(a)=\frac{2}{\log 2}(a+rh/(q\ell))$, where $z=e^{-2a}$, $r=(1-z)/(1+z)$, $q=4z/(1+z)^2$, $\ell=a+\log(1+z)$ and $h=\log(1+z)+2az/(1+z)$.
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

theorem GeneralCK.Certificates.E8TAxisProd0001EndpointWitnesses.wholeCLower_contains :
    wholeCLowerYBox.Contains (Y (lower E8TAxisProd0001PaddedInputs.wholeCInput.alpha)) := by sorry
