-- Prove2me | Theorems.hex_9e.hex_d3.Thm_CVQKD_Security_correlatedIdeal_positive
-- name    : CVQKD.Security.correlatedIdeal_positive
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:07.319421+00:00
-- url     : https://prove2.me/theorems/9ed3b3e3-169c-5d55-b88c-2d3045ebc2c5
-- title:
--   correlated Ideal positive (Security.OutputProperties)
-- statement:
--   In the `CVQKD.Security.OutputProperties` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Security.correlatedIdeal_positive`) establishes the formalized property **correlated Ideal positive** within the composable trace-distance security definitions and flagged real/ideal output states framework.
--
--   Module context: Positivity, actual retained marginals and exact total mass for the literal joint-key/abort state. These establish that the distance endpoint compares physical subnormalised states and that no abort mass is silently discarded.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.correlatedIdeal_positive` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Security.correlatedIdeal_positive (ρ : K × K → HermitianTC E) (hρ : ∀ ab, Positive (ρ ab)) (ab : K × K) : Positive (correlatedIdeal ρ ab)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/OutputProperties.lean#L17-L26

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! Positivity, actual retained marginals and exact total mass for the literal
joint-key/abort state. These establish that the distance endpoint compares
physical subnormalised states and that no abort mass is silently discarded. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Security.correlatedIdeal_positive (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) (ab : K × K) : Positive (correlatedIdeal ρ ab) := by sorry
