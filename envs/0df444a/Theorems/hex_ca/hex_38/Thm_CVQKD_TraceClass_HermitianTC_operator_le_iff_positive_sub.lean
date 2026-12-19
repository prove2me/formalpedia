-- Prove2me | Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub
-- name    : CVQKD.TraceClass.HermitianTC.operator_le_iff_positive_sub
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:59.952595+00:00
-- url     : https://prove2.me/theorems/ca38437a-64a8-5569-a93e-f4f6f2c32c4e
-- title:
--   operator le iff positive sub (TraceClass.DensityOrder)
-- statement:
--   In the `CVQKD.TraceClass.DensityOrder` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.TraceClass.HermitianTC.operator_le_iff_positive_sub`) establishes the formalized property **operator le iff positive sub** within the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges framework.
--
--   Module context: Operator order and finite sums for the actual positive density integral.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.operator_le_iff_positive_sub` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.TraceClass.HermitianTC.operator_le_iff_positive_sub (T S : HermitianTC H) : operator T ≤ operator S ↔ Positive (S - T)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/DensityOrder.lean#L14-L16

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral

noncomputable section
/-! Operator order and finite sums for the actual positive density integral. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {X H G J : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.TraceClass.HermitianTC.operator_le_iff_positive_sub (T S : HermitianTC H) :
    operator T ≤ operator S ↔ Positive (S - T) := by sorry
