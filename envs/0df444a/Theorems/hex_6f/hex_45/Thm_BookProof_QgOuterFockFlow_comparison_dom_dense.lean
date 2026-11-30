-- Prove2me | Theorems.hex_6f.hex_45.Thm_BookProof_QgOuterFockFlow_comparison_dom_dense
-- name    : BookProof.QgOuterFockFlow.comparison_dom_dense
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-01T20:31:23.770231+00:00
-- url     : https://prove2.me/theorems/6f4571cd-adee-404d-b930-a6320be1790c
-- title:
--   The Lean 4 theorem `comparison_dom_dense` in the `ChapterQgOuterFockFlow` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `comparison_dom_dense` in the `ChapterQgOuterFockFlow` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterQgOuterFockFlow.lean

-- Generated from ChapterQgOuterFockFlow.lean — theorem BookProof.QgOuterFockFlow.comparison_dom_dense
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_2c.hex_26.Def_ChapterNavierStokesCanonicalVector
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_4f.hex_6d.Def_ChapterA4
open BookProof.NavierStokesFlow.CanonicalVector
open BookProof.QgOuterFockFL



open Filter Topology
open BookProof.FarisLavine BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.StoneBridge BookProof.ChapterStoneResolvent BookProof.EsaClosure
open BookProof.ChapterSirkTrotterKato

noncomputable section

theorem BookProof.QgOuterFockFlow.comparison_dom_dense {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (C : Comparison F) : Dense ((C.dom : Submodule ℂ F) : Set F) := by sorry
