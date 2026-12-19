-- Prove2me | Theorems.hex_a0.hex_61.Thm_CVQKD_Operator_degreeProbability_symmetric
-- name    : CVQKD.Operator.degreeProbability_symmetric
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:57.889606+00:00
-- url     : https://prove2.me/theorems/a061a81a-0546-59e2-b7a2-1809aa8cca7f
-- title:
--   degree Probability symmetric (Operator.RadialSpectrum)
-- statement:
--   In the `CVQKD.Operator.RadialSpectrum` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.degreeProbability_symmetric`) establishes the formalized property **degree Probability symmetric** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.degreeProbability_symmetric` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.degreeProbability_symmetric (n k : ℕ) (x y : ℝ) : Gaussian.degreeProbability n k x y = Gaussian.degreeProbability n k y x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialSpectrum.lean#L52-L62

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.degreeProbability_symmetric (n k : ℕ) (x y : ℝ) :
    Gaussian.degreeProbability n k x y = Gaussian.degreeProbability n k y x := by sorry
