-- Prove2me | Theorems.hex_d7.hex_54.Thm_RSGPaper_ChartCapture_capture
-- name    : RSGPaper.ChartCapture.capture
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T06:17:24.032766+00:00
-- url     : https://prove2.me/theorems/d75419a6-e627-5839-9f85-92c4afddb2eb
-- title:
--   Bounded encoding of a compatible affine-chart candidate
-- statement:
--   In a connected graph, a compatible chart model satisfying the root condition for the full-system case has a candidate index within the enumeration bound whenever its chart has a positive label dimension. The decoded kernel is the given one, and the encoded root witness passes its test.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon preprint 2611.01261v2, https://hexagonmath.org/2611.01261v2, Theorem 5.3 and its proof.

import Definitions.hex_74.hex_e2.Def_rsg_paper_chart_semantics

open RSGRecognition RSGPaper.ChartLiftFamilies RSGPaper.ChartTestSemantics
open RSGPaper.ChartCompleteness RSGPaper.ChartRoot RSGPaper.ChartCheckerCorrect

theorem RSGPaper.ChartCapture.capture {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (full : Bool) (connected : G.Connected) (D : Kernel ch) (lift : RSGPaper.Pos ch.d → Profiles ch)
    (candidate : Candidate G ch D lift) (rootTest : full = true → RootTest G ch D) (positive : 0 < ch.r) :
    Captures G isAdj ch full D := by sorry
