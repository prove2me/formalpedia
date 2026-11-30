-- Prove2me | Theorems.hex_85.hex_20.Thm_GeneralCK_Certificates_E8TAxisProd0001EndpointWitnesses_wholeB_covers_slope
-- name    : GeneralCK.Certificates.E8TAxisProd0001EndpointWitnesses.wholeB_covers_slope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T02:23:28.566831+00:00
-- url     : https://prove2.me/theorems/85203e07-8408-42ae-a691-f16eb9f36f34
-- title:
--   E8 production cell 0001 whole-cell B: inverse-slope coverage
-- statement:
--   The padded inverse bracket contains a positive preimage under Y of 2s+t for every slope between its exact minimum and maximum over the cell rectangle. Here $Y(a)=\frac{2}{\log 2}(a+rh/(q\ell))$, where $z=e^{-2a}$, $r=(1-z)/(1+z)$, $q=4z/(1+z)^2$, $\ell=a+\log(1+z)$ and $h=\log(1+z)+2az/(1+z)$.
-- source:
--   https://github.com/dpwoodru/general-courtade-kumar-lean/releases/tag/v1.0

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Definitions.hex_9c.hex_67.Def_GeneralCK_E8_Prod0001_inputs
import Definitions.hex_d4.hex_4d.Def_GeneralCK_E8_interval_checkers
import Definitions.hex_7f.hex_4f.Def_GeneralCK_E8_semantic_core

open GeneralCK GeneralCK.Certificates
open Set DyadicInterval E8TAxisStableInterval E8TAxisStableScalar
open E8TAxisFirstCellInverseCoverage E8TAxisProd0001Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem GeneralCK.Certificates.E8TAxisProd0001EndpointWitnesses.wholeB_covers_slope {s : ℝ} (hs : s ∈ Icc (2 * sLower + tLower) (2 * sUpper + tUpper)) :
    ∃ a : ℝ, E8TAxisProd0001PaddedInputs.wholeBInput.alpha.Contains a ∧
      0 < a ∧ Y a = s := by sorry
