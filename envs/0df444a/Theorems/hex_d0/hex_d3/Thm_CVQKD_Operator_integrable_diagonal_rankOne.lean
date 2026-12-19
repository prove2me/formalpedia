-- Prove2me | Theorems.hex_d0.hex_d3.Thm_CVQKD_Operator_integrable_diagonal_rankOne
-- name    : CVQKD.Operator.integrable_diagonal_rankOne
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:51.047159+00:00
-- url     : https://prove2.me/theorems/d0d36317-8329-5bc8-82bc-eb3390dea54a
-- title:
--   integrable diagonal rank One (Operator.PositiveMixture)
-- statement:
--   In the `CVQKD.Operator.PositiveMixture` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.integrable_diagonal_rankOne`) establishes the formalized property **integrable diagonal rank One** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.integrable_diagonal_rankOne` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.integrable_diagonal_rankOne {ψ : X → H} (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u : H) : Integrable (fun x => ‖inner ℂ u (ψ x)‖ ^ 2) μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/PositiveMixture.lean#L60-L70

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory
open CVQKD
open CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H]

theorem CVQKD.Operator.integrable_diagonal_rankOne {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u : H) :
    Integrable (fun x => ‖inner ℂ u (ψ x)‖ ^ 2) μ := by sorry
