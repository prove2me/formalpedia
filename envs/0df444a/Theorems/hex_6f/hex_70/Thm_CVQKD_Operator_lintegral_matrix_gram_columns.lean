-- Prove2me | Theorems.hex_6f.hex_70.Thm_CVQKD_Operator_lintegral_matrix_gram_columns
-- name    : CVQKD.Operator.lintegral_matrix_gram_columns
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:38.15431+00:00
-- url     : https://prove2.me/theorems/6f70289b-7e68-51a8-b84a-d68f4cfeab71
-- title:
--   lintegral matrix gram columns (Operator.ColumnRadial)
-- statement:
--   In the `CVQKD.Operator.ColumnRadial` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.lintegral_matrix_gram_columns`) establishes the following result: The actual ordinary-volume Gram-coordinate identity. The exceptional first column z=0 is a proved null set; no invertibility of the parameter matrix is used.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 4 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.lintegral_matrix_gram_columns` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.lintegral_matrix_gram_columns (H : ℝ → ℝ → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) : (∫⁻ A : ParameterMatrix, H ((A.conjTranspose * A).trace.re) (Complex.normSq A.det)) = ENNReal.ofReal (Real.pi ^ 4) * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u * ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi 0, H (u + p.1 + p.2) (u * p.2)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/ColumnRadial.lean#L235-L273

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_fa.hex_63.Def_CVQKD_Operator_ColumnRadial
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Metric
open scoped BigOperators ENNReal CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.lintegral_matrix_gram_columns (H : ℝ → ℝ → ℝ≥0∞)
    (hH : Measurable (Function.uncurry H)) :
    (∫⁻ A : ParameterMatrix, H ((A.conjTranspose * A).trace.re) (Complex.normSq A.det)) =
      ENNReal.ofReal (Real.pi ^ 4) *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u *
          ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi 0, H (u + p.1 + p.2) (u * p.2) := by sorry
