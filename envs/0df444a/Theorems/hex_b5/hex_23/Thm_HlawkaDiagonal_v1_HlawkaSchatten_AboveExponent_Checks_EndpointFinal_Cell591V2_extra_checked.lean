-- Prove2me | Theorems.hex_b5.hex_23.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell591V2_extra_checked
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell591V2.extra_checked
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T07:00:53.441808+00:00
-- url     : https://prove2.me/theorems/b5232aaa-601c-57f6-8de8-842a69af5569
-- title:
--   Endpoint certificate extra_checked: EndpointCell591V2FinalV2
-- statement:
--   Original extra_checked statement from HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell591V2FinalV2, retaining the exact fixed rational data and every source hypothesis. The formal statement records the precise computational certificate equality.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/EndpointFinal/EndpointCell591V2FinalV2.lean; Git blob ae29b9c64899c60b4d652d91616c97b149e0c48b; source SHA-256 fe5c8ec35b1c0edd3cec20dfc29b74a16d62e360d0cc72b85f9c0deba8e2a37b; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_65.hex_c6.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell591V2FinalV2
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell591V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell591V2.extra_checked : extraGuards.all (HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards.check (nodes.map Node.bounds)) = true := by sorry
