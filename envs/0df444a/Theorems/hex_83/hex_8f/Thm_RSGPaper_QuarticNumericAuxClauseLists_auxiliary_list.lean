-- Prove2me | Theorems.hex_83.hex_8f.Thm_RSGPaper_QuarticNumericAuxClauseLists_auxiliary_list
-- name    : RSGPaper.QuarticNumericAuxClauseLists.auxiliary_list
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:23:18.836151+00:00
-- url     : https://prove2.me/theorems/838fa048-dc60-5600-a87a-ae32f08329d1
-- title:
--   Ordered auxiliary clause rows
-- statement:
--   Under the storage bounds and validity of each raw clause, the auxiliary rows emitted in a channel encode the typed auxiliary guard list entry by entry in the same order.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericAuxClauseLists.auxiliary_list :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      2 ^ RSGPaper.QuarticChannelLayout.dataWidth s ≤ List.length fuel →
        2 ^ (s + 1) ≤ List.length fuel →
          0 < s →
            ∀ (data : List RSGPaper.QuarticNumericSAT.RawGuardClause),
              (∀ c ∈ data, RSGPaper.QuarticNumericClauseInput.ValidClause s c) →
                ∀ (ops : RSGPaper.QuarticEffectiveGuards.Operations s) (j : RSGPaper.QuarticGraphSteps.Channel),
                  List.Forall₂ RSGPaper.QuarticNumericLocalForms.EncodesEntry
                    (List.flatMap
                      (RSGPaper.QuarticNumericGuards.auxiliaryRows
                        (RSGPaper.QuarticNumericDirections.config fuel s,
                          RSGPaper.QuarticNumericModel.prepared (fuel, s))
                        ↑j)
                      data)
                    (RSGPaper.QuarticGuardClauseEntries.auxiliary
                      (List.map (RSGPaper.QuarticNumericSATCorrect.decode s) data) j Bool.false ops.direction
                      ops.direction_correct ops.tensor ops.tensor_correct ops.auxiliaryCouple
                      ops.auxiliaryCouple_correct) := by sorry
