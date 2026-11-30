-- Prove2me | Theorems.hex_99.hex_e2.Thm_RSGPaper_QuarticSATEncoding_exact_reduction
-- name    : RSGPaper.QuarticSATEncoding.exact_reduction
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:29.015871+00:00
-- url     : https://prove2.me/theorems/99e28b17-ffa3-5d03-bd2e-9d2297926e7a
-- title:
--   SAT correspondence for the quartic clause data
-- statement:
--   The signed real-slot constraints of the quartic construction are satisfiable exactly when the input 3-SAT formula is satisfiable. Equality links ensure that repeated occurrences of each input variable have a common value.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticSATEncoding.exact_reduction :
∀ (φ : RSGRecognition.Formula),
  (∃ w, RSGPaper.QuarticSufficiency.Satisfies (RSGPaper.QuarticSATEncoding.clauses φ) w) ↔ RSGRecognition.Satisfiable φ := by sorry
