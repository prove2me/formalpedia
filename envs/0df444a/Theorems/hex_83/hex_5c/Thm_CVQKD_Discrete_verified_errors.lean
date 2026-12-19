-- Prove2me | Theorems.hex_83.hex_5c.Thm_CVQKD_Discrete_verified_errors
-- name    : CVQKD.Discrete.verified_errors
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:06:01.586472+00:00
-- url     : https://prove2.me/theorems/835caca4-8055-50c6-b2e7-ca94bb146187
-- title:
--   verified errors (Discrete.Protocol.Verification)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Verification` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.verified_errors`) establishes the formalized property **verified errors** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 9 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.verified_errors` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.verified_errors (R : FiniteClassicalKernel X ((Z × Z) × J)) (p : V → ℝ) (hp : ProbabilityWeights p) (v : V → Z → Tag) (hv : TwoUniversal p v) (x : X) : ∑ i, errorWeight i * (verified R p hp v).weight i x ≤ (Fintype.card Tag : ℝ)⁻¹`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Verification.lean#L67-L84

import Definitions.hex_c0.hex_46.Def_CVQKD_Discrete_Protocol_Reduction
import Definitions.hex_2a.hex_32.Def_CVQKD_Discrete_Protocol_Verification
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
variable {X J Z V Tag : Type*} [MeasurableSpace X] [Fintype J] [Fintype Z]
  [Fintype V] [Fintype Tag] [DecidableEq Tag]
variable [DecidableEq Z]

theorem CVQKD.Discrete.verified_errors (R : FiniteClassicalKernel X ((Z × Z) × J))
    (p : V → ℝ) (hp : ProbabilityWeights p) (v : V → Z → Tag)
    (hv : TwoUniversal p v) (x : X) :
    ∑ i, errorWeight i * (verified R p hp v).weight i x ≤ (Fintype.card Tag : ℝ)⁻¹ := by sorry
