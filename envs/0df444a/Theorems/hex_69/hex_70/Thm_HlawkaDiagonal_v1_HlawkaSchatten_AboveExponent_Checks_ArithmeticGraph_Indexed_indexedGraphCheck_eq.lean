-- Prove2me | Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed.indexedGraphCheck_eq
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T03:54:07.621039+00:00
-- url     : https://prove2.me/theorems/6970d1a2-91cd-5ddb-908c-a8819f31fc6c
-- title:
--   Indexed arithmetic graph checker equality
-- statement:
--   Original indexedGraphCheck_eq statement from HlawkaSchatten.AboveExponent.Checks.IndexedGraph, retaining the exact fixed rational data and every source hypothesis. The formal statement records the precise computational certificate equality.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/IndexedGraph.lean; Git blob 90f8a5d0338b7e581f3817948f4a2812918e8eea; source SHA-256 8ce33102f9695a688cd6963ee2d4dee0ee58a4e4dbe6203bc77e008d6705e2ad; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Init.Data.Array.Lemmas

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed.indexedGraphCheck_eq (I : Array RatBounds) (nodes : List Node) (guards : List NamedGuard) :
    indexedGraphCheck I nodes guards = graphCheck I.toList nodes guards := by sorry
