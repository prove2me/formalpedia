-- Prove2me | Theorems.hex_8f.hex_72.Thm_RSGPaper_QuarticNumericAuxClauseCorrect_coefficients
-- name    : RSGPaper.QuarticNumericAuxClauseCorrect.coefficients
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:22:41.410737+00:00
-- url     : https://prove2.me/theorems/8f7258e4-fd53-5d55-9ed5-aec5f651a56e
-- title:
--   Coefficients of an auxiliary clause row
-- statement:
--   Under the field and label storage assumptions, the executable auxiliary clause mask contains the coefficients of the typed row combining the linear auxiliary part and the auxiliary slope.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericAuxClauseCorrect.coefficients :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    2 ^ (s + 1) ≤ List.length fuel →
      RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
        ∀ (u l : RSGPaper.QuarticLiteralDirection.Data s)
          (ann : RSGPaper.QuarticAuxJoint.Ann u (RSGPaper.CubicGauge.dotLinear l)),
          have cfg := RSGPaper.QuarticNumericDirections.config fuel s;
          RSGPaper.QuarticNumericLocalForms.Coefficients s
            (RSGPaper.QuarticNumericCouplers.auxiliaryClause (cfg, RSGPaper.QuarticNumericModel.prepared (fuel, s))
                  (RSGPaper.ChartNumericInput.vectorCode u) (RSGPaper.ChartNumericInput.vectorCode l)).2.1
            (RSGPaper.QuarticGuardTable.dataRow
                (RSGPaper.CubicGauge.dotLinear l ∘ₗ RSGPaper.QuarticCoreProjection.auxPart s) +
              RSGPaper.QuarticGuardTable.firstRow
                (RSGPaper.QuarticAuxJoint.row u (RSGPaper.CubicGauge.dotLinear l) ann)) := by sorry
