-- Prove2me | Theorems.hex_55.hex_ce.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell590V2_extra_checked
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell590V2.extra_checked
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T07:00:53.367104+00:00
-- url     : https://prove2.me/theorems/55ce064b-5a5f-5933-bff0-ec8891c9c2cf
-- title:
--   Endpoint certificate extra_checked: EndpointCell590V2FinalV2
-- statement:
--   Original extra_checked statement from HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell590V2FinalV2, retaining the exact fixed rational data and every source hypothesis. The formal statement records the precise computational certificate equality.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/EndpointFinal/EndpointCell590V2FinalV2.lean; Git blob 6c7eee1bf4f919413d98e9913f7f83cad6480909; source SHA-256 10ea36fa8f4ebd00c6f08bc377c18c7d6a9be5439c710597a7158b8f58d169e2; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_0c.hex_2a.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell590V2FinalV2
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell590V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell590V2.extra_checked : extraGuards.all (HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards.check (nodes.map Node.bounds)) = true := by sorry
