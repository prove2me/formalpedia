-- Prove2me | Theorems.hex_80.hex_f0.Thm_RSGPaper_QuarticChartDegree_colored_bounds
-- name    : RSGPaper.QuarticChartDegree.colored_bounds
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:30.318642+00:00
-- url     : https://prove2.me/theorems/80f066e3-8360-576f-82e0-cf4a52ff231b
-- title:
--   Binary chart and degree bound for colored quartic automorphisms
-- statement:
--   Every color-preserving automorphism of the colored quartic Cayley graph has the specified binary chart representation with vanishing fourth profile differences.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticChartDegree.colored_bounds :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  have R := RSGPaper.QuarticGuardTable.rules clauses;
  have C :=
    RSGPaper.QuarticColoredChart.chart (fun x => RSGPaper.QuarticCanonicalProfiles.posWidth side) fun x =>
      RSGPaper.QuarticCanonicalProfiles.labWidth side;
  ∀ (g : ↥(RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette R))),
    ∃ a f, ↑g = RSGPaper.ChartTransporters.perm C a f ∧ RSGPaper.QuarticChartCentral.Vanishes C 4 f := by sorry
