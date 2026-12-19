-- Prove2me | Theorems.hex_4f.hex_a8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell630V2_CertificateParts_graph_checked_1
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell630V2.CertificateParts.graph_checked_1
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T07:18:07.639652+00:00
-- url     : https://prove2.me/theorems/4fa85795-71e1-5adc-9559-f6a23a5ed131
-- title:
--   Arithmetic certificate part 2/3: Cell630V2
-- statement:
--   For the fixed rational certificate in Cell630V2, arithmetic nodes 384 through 767 all satisfy the checker when preceded by their recorded bounds. This is one contiguous component of the source certificate; it adds no hypotheses.
-- source:
--   Auxiliary finite-check subgoal derived from the pinned source certificate. Original root reference: Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/EndpointFinal/EndpointCell630V2FinalV3.lean; Git blob 90674c10d9b0f5755ddc3faf23857d1ec34488d8; source SHA-256 e356fc6497ddb6ba137a566df6c7804fcc2b9ba63fa90786d758d88348a4997b; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only. Proof-local finite-check partition into 32-node chunks under a proved Boolean append identity; original statement and every source certificate datum unchanged. This helper states the contiguous restriction to nodes [384, 768) of that exact nodes table. The final assembly retains the original root statement; no additional hypothesis is introduced.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_f4.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell630V2FinalV3
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell630V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell630V2.CertificateParts.graph_checked_1 : checkFrom inputs.toList ((nodes.take 384).map Node.bounds) ((nodes.drop 384).take 384) = true := by sorry
