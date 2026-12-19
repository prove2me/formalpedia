-- Prove2me | Theorems.hex_78.hex_b8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell594V2_extra_checked
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell594V2.extra_checked
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T07:00:53.678539+00:00
-- url     : https://prove2.me/theorems/78b81a8e-43f2-5332-b48d-29b13299026f
-- title:
--   Endpoint certificate extra_checked: EndpointCell594V2FinalV2
-- statement:
--   Original extra_checked statement from HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell594V2FinalV2, retaining the exact fixed rational data and every source hypothesis. The formal statement records the precise computational certificate equality.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/EndpointFinal/EndpointCell594V2FinalV2.lean; Git blob 568bcecdc7bd8869435dd3d75e96f508d2a97588; source SHA-256 1b67f5da05eddf6b2ecd744c5631ee52dbbe3b634d85906ed3fbb9b0c6e17aad; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_2f.hex_4e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell594V2FinalV2
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell594V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell594V2.extra_checked : extraGuards.all (HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards.check (nodes.map Node.bounds)) = true := by sorry
