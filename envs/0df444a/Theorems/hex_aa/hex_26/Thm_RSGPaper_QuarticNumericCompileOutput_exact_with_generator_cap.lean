-- Prove2me | Theorems.hex_aa.hex_26.Thm_RSGPaper_QuarticNumericCompileOutput_exact_with_generator_cap
-- name    : RSGPaper.QuarticNumericCompileOutput.exact_with_generator_cap
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T21:09:15.45209+00:00
-- url     : https://prove2.me/theorems/aa2670d3-c174-580b-b3d5-de7434db54d9
-- title:
--   Exact output of the generator-capped graph encoder
-- statement:
--   For a padded input whose numeric step masks match the intended rules, the encoder writes the expected graph and chart followed by the shorter generating list.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and its proof

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
set_option autoImplicit false
set_option maxRecDepth 8000

theorem RSGPaper.QuarticNumericCompileOutput.exact_with_generator_cap :
∀ {s : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause s)) (fuel labels table : RSGRecognition.Word)
  (width : List.length table = RSGPaper.QuarticEffectiveExport.TableWidth s)
  (ss : List RSGPaper.QuarticNumericPalette.Step),
  RSGPaper.QuarticEffectiveExport.vertexCount s ≤ List.length fuel →
    List.Forall₂
        (RSGPaper.QuarticNumericKernelCorrect.StepMask (RSGPaper.QuarticNumericCompileOutput.base s fuel)
          (RSGPaper.QuarticNumericCompileOutput.selectedRules clauses))
        (RSGPaper.QuarticNumericCompileOutput.selectedSteps clauses) ss →
      RSGPaper.QuarticNumericEmit.encode (RSGPaper.QuarticNumericCompileOutput.coloring s fuel labels ss)
          (RSGPaper.QuarticNumericCompileOutput.numericGeneratorsWithCap s fuel table ss) =
        RSGPaper.QuarticEffectiveExport.emitWithCap clauses labels table width := by sorry
