-- Prove2me | Theorems.hex_ad.hex_60.Thm_RSGPaper_QuarticNumericTripleCorrect_triple_exact
-- name    : RSGPaper.QuarticNumericTripleCorrect.triple_exact
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:27:34.05134+00:00
-- url     : https://prove2.me/theorems/ad6049f7-50a9-5108-aaba-2d973bfed5c8
-- title:
--   Correctness of an individual triple guard
-- statement:
--   With the required storage, three indices in distinct data groups and the first index outside the real data coordinates give a numeric triple guard encoding the typed guard for the same indices.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericTripleCorrect.triple_exact :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    2 ^ (s + 1) ≤ List.length fuel →
      RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
        ∀ {cs : List (RSGPaper.QuarticGuardTable.Clause s)} {ch : RSGPaper.QuarticGraphSteps.Channel} {copy : Bool}
          (i j k : RSGPaper.QuarticChannelLayout.DataIndex s) (special : ¬RSGPaper.QuarticFreeEntries.IsReal i)
          (ij : RSGPaper.QuarticChannelLayout.dataGroup i ≠ RSGPaper.QuarticChannelLayout.dataGroup j)
          (ik : RSGPaper.QuarticChannelLayout.dataGroup i ≠ RSGPaper.QuarticChannelLayout.dataGroup k)
          (jk : RSGPaper.QuarticChannelLayout.dataGroup j ≠ RSGPaper.QuarticChannelLayout.dataGroup k),
          RSGPaper.QuarticNumericLocalForms.EncodesEntry
            (RSGPaper.QuarticNumericCouplers.triple
              (RSGPaper.QuarticNumericDirections.config fuel s, RSGPaper.QuarticNumericModel.prepared (fuel, s))
              ↑((RSGPaper.QuarticSliceCoefficients.index s) i) ↑((RSGPaper.QuarticSliceCoefficients.index s) j)
              ↑((RSGPaper.QuarticSliceCoefficients.index s) k))
            (RSGPaper.QuarticGuardEntries.entry (RSGPaper.QuarticGuardTable.Request.fixedTriple (clauses := cs) (channel := ch) (copy := copy) i j k special ij ik jk)) := by sorry
