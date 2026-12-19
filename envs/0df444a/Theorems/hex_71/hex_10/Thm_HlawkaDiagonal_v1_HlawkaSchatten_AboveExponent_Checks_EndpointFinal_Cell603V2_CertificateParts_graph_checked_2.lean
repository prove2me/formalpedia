-- Prove2me | Theorems.hex_71.hex_10.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell603V2_CertificateParts_graph_checked_2
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell603V2.CertificateParts.graph_checked_2
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T07:04:56.043233+00:00
-- url     : https://prove2.me/theorems/71109d3e-f66e-5472-af0d-d438cc6081c7
-- title:
--   Arithmetic certificate part 3/3: Cell603V2
-- statement:
--   For the fixed rational certificate in Cell603V2, arithmetic nodes 768 through 1079 all satisfy the checker when preceded by their recorded bounds. This is one contiguous component of the source certificate; it adds no hypotheses.
-- source:
--   Auxiliary finite-check subgoal derived from the pinned source certificate. Original root reference: Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/EndpointFinal/EndpointCell603V2FinalV3.lean; Git blob a0bdc5750667a7d01dc43bd37a4b5c982ba9e3ed; source SHA-256 b8378491ec24bf6a0e50247433656d1b9998fa9268e489f8b572e322d6cd044e; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only. Proof-local finite-check partition into 32-node chunks under a proved Boolean append identity; original statement and every source certificate datum unchanged. This helper states the contiguous restriction to nodes [768, 1080) of that exact nodes table. The final assembly retains the original root statement; no additional hypothesis is introduced.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_97.hex_7f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell603V2FinalV3
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell603V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell603V2.CertificateParts.graph_checked_2 : checkFrom inputs.toList ((nodes.take 768).map Node.bounds) (nodes.drop 768) = true := by sorry
