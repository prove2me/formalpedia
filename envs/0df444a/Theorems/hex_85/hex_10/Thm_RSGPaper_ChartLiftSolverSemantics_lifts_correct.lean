-- Prove2me | Theorems.hex_85.hex_10.Thm_RSGPaper_ChartLiftSolverSemantics_lifts_correct
-- name    : RSGPaper.ChartLiftSolverSemantics.lifts_correct
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T06:17:24.709458+00:00
-- url     : https://prove2.me/theorems/8510558e-d092-5b2e-8652-52d9569eeec0
-- title:
--   Equivalence of numeric and mathematical affine-chart lift conditions
-- statement:
--   For a decoded candidate with a translation-invariant kernel whose pure elements preserve the graph and satisfy the edge center conditions, the checker succeeds on its binary lift equations exactly when a family of lifts gives the required automorphism support and edge tests.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon preprint 2611.01261v2, https://hexagonmath.org/2611.01261v2, Theorem 5.3 and its proof.

import Definitions.hex_74.hex_e2.Def_rsg_paper_chart_semantics

open RSGRecognition RSGPaper.ChartLiftFamilies RSGPaper.ChartActions RSGPaper.ChartTransporters
open RSGPaper.ChartLinearLifts RSGPaper.ChartTestSemantics RSGPaper.ChartPackedSemantics
open RSGPaper.ChartPackedEquations RSGPaper.ChartModelBits RSGPaper.ChartNumericInput

theorem RSGPaper.ChartLiftSolverSemantics.lifts_correct {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (mask : ℕ)
    (invariant : ∀ (a : RSGPaper.Pos ch.d) (f : Profiles ch),
      f ∈ (kernel G isAdj ch mask).range → shiftProfile ch a f ∈ (kernel G isAdj ch mask).range)
    (pure : ∀ f ∈ (kernel G isAdj ch mask).range, perm ch 0 f ∈ GraphAut G)
    (centers : EdgeCenters G ch (kernel G isAdj ch mask).range) :
    liftsExist (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask) = true ↔
      ∃ (lift : RSGPaper.Pos ch.d → Profiles ch) (laws : Closed ch (kernel G isAdj ch mask).range lift),
        support ch (kernel G isAdj ch mask).range lift laws ≤ GraphAut G ∧
          EdgeTests G ch (kernel G isAdj ch mask).range lift := by sorry
