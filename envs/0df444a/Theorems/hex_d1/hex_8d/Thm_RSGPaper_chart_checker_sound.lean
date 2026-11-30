-- Prove2me | Theorems.hex_d1.hex_8d.Thm_RSGPaper_chart_checker_sound
-- name    : RSGPaper.chart_checker_sound
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T05:59:36.678192+00:00
-- url     : https://prove2.me/theorems/d18d4955-1952-5385-a493-2a5ec3c752d8
-- title:
--   Soundness of the affine-chart candidate checker
-- statement:
--   In a connected graph with at least two vertices, acceptance of a candidate by the finite checker implies that the graph admits an edge or full system whose witnesses lie in the given binary affine chart.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon preprint 2611.01261v2, https://hexagonmath.org/2611.01261v2, Theorem 5.3 and its proof.

import Definitions.hex_08.hex_ff.Def_rsg_paper_chart_checker
open RSGRecognition

theorem RSGPaper.chart_checker_sound (full : Bool) (n : ℕ) (G : SimpleGraph (Fin n))
    (adj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (connected : G.Connected) (large : 2 ≤ n) (mask : ℕ)
    (accepted : RSGPaper.ChartKernelChecks.test full
      (RSGPaper.ChartNumericInput.read (RSGPaper.chartInstanceWord G adj ch)) mask = true) :
    RSGPaper.ChartCheckerCorrect.HasChartSystem G ch (RSGPaper.ChartCheckerCorrect.kind full) := by sorry
