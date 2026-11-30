-- Prove2me | Theorems.hex_a7.hex_34.Thm_RSGPaper_QuarticNumericCompileOutput_exact
-- name    : RSGPaper.QuarticNumericCompileOutput.exact
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:56:01.772092+00:00
-- url     : https://prove2.me/theorems/a734bc18-0f99-50e9-8056-9cba716ca848
-- title:
--   Exact graph and generator output of the quartic compiler
-- statement:
--   Given a correctly encoded ordered step schedule and enough room for the enumeration, the executable output equals the encoding of the numbered graph, its binary chart, and its automorphism generators. The table word has the prescribed width.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericCompileOutput.exact :
∀ {s : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause s)) (fuel labels table : RSGRecognition.Word)
  (width : List.length table = RSGPaper.QuarticEffectiveExport.TableWidth s)
  (ss : List RSGPaper.QuarticNumericPalette.Step),
  RSGPaper.QuarticEffectiveExport.vertexCount s ≤ List.length fuel →
    List.Forall₂
        (RSGPaper.QuarticNumericKernelCorrect.StepMask (RSGPaper.QuarticNumericCompileOutput.base s fuel)
          (RSGPaper.QuarticNumericCompileOutput.selectedRules clauses))
        (RSGPaper.QuarticNumericCompileOutput.selectedSteps clauses) ss →
      RSGPaper.QuarticNumericEmit.encode (RSGPaper.QuarticNumericCompileOutput.coloring s fuel labels ss)
          (RSGPaper.QuarticNumericCompileOutput.numericGenerators s fuel table ss) =
        RSGPaper.QuarticEffectiveExport.emit clauses labels table width := by sorry
