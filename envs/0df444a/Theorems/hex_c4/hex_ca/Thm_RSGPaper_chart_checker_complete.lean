-- Prove2me | Theorems.hex_c4.hex_ca.Thm_RSGPaper_chart_checker_complete
-- name    : RSGPaper.chart_checker_complete
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T05:59:36.4276+00:00
-- url     : https://prove2.me/theorems/c4caf1b3-0aaf-558e-b21b-9cbd69697b78
-- title:
--   Completeness of the affine-chart candidate checker
-- statement:
--   In a connected graph with at least two vertices, if the given binary affine chart contains the witnesses of an edge or full system, then a candidate below the finite enumeration bound is accepted by the checker.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon preprint 2611.01261v2, https://hexagonmath.org/2611.01261v2, Theorem 5.3 and its proof.

import Definitions.hex_08.hex_ff.Def_rsg_paper_chart_checker
open RSGRecognition

theorem RSGPaper.chart_checker_complete (full : Bool) (n : ℕ) (G : SimpleGraph (Fin n))
    (adj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (connected : G.Connected) (large : 2 ≤ n)
    (has : RSGPaper.ChartCheckerCorrect.HasChartSystem G ch (RSGPaper.ChartCheckerCorrect.kind full)) :
    ∃ mask < RSGPaper.ChartBudget.cap (RSGPaper.chartInstanceWord G adj ch),
      RSGPaper.ChartKernelChecks.test full
        (RSGPaper.ChartNumericInput.read (RSGPaper.chartInstanceWord G adj ch)) mask = true := by sorry
