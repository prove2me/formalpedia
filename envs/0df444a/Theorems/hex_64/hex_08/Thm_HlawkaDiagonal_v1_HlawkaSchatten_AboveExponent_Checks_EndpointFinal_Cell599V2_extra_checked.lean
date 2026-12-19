-- Prove2me | Theorems.hex_64.hex_08.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell599V2_extra_checked
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell599V2.extra_checked
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T07:01:20.049149+00:00
-- url     : https://prove2.me/theorems/6408574d-b113-5b2d-a0c1-9c7176d58111
-- title:
--   Endpoint certificate extra_checked: EndpointCell599V2FinalV2
-- statement:
--   Original extra_checked statement from HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell599V2FinalV2, retaining the exact fixed rational data and every source hypothesis. The formal statement records the precise computational certificate equality.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/EndpointFinal/EndpointCell599V2FinalV2.lean; Git blob 4276956f5eea132f269f242fde0ba77fc6938658; source SHA-256 2e0d492032dd2da5d01eb7bd5805db8f47861f007ef7486373b220e1b9cac171; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_31.hex_2e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell599V2FinalV2
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell599V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell599V2.extra_checked : extraGuards.all (HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards.check (nodes.map Node.bounds)) = true := by sorry
