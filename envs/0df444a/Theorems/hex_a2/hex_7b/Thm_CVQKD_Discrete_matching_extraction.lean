-- Prove2me | Theorems.hex_a2.hex_7b.Thm_CVQKD_Discrete_matching_extraction
-- name    : CVQKD.Discrete.matching_extraction
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:15:31.990264+00:00
-- url     : https://prove2.me/theorems/a27bc6fb-1e59-58e1-a5c1-683885dd0e9e
-- title:
--   matching extraction (Discrete.Matching.Matched)
-- statement:
--   In the `CVQKD.Discrete.Matching.Matched` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.matching_extraction`) establishes the following result: Only equal raw pairs have to pass the virtual test. Unequal pairs have no optical support restriction.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 8, importing 12 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.matching_extraction` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.matching_extraction {f g : X → HermitianTC E} (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) (hm : (∫ x, realTrace (f x) ∂μ) ≤ 1) (S : Set X) (hS : ∀ z j x, x ∉ S → R.weight ((z,z),j) x = 0) (hi : Integrable (S.indicator f) μ) (hg : Integrable g μ) (hq : ∀ᵐ x ∂μ, Positive (g x)) {d δ a : ℝ} (hd : (∫ x, ‖S.indicator f x - g x‖ ∂μ) ≤ d) (hδ : 0 ≤ δ) (he : ∀ x, ∑ i, errorWeight i * R.weig...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/Matched.lean#L54-L82

import Definitions.hex_c6.hex_87.Def_CVQKD_Discrete_Matching_ErrorBranch
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
import Definitions.hex_b9.hex_fc.Def_CVQKD_Discrete_Protocol_Raw
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_7e.hex_da.Def_CVQKD_Discrete_Protocol_Smoothing
import Definitions.hex_2a.hex_32.Def_CVQKD_Discrete_Protocol_Verification
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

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
variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (R : FiniteClassicalKernel X ((Z × Z) × J))

theorem CVQKD.Discrete.matching_extraction {f g : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (hm : (∫ x, realTrace (f x) ∂μ) ≤ 1)
    (S : Set X) (hS : ∀ z j x, x ∉ S → R.weight ((z,z),j) x = 0)
    (hi : Integrable (S.indicator f) μ) (hg : Integrable g μ) (hq : ∀ᵐ x ∂μ, Positive (g x))
    {d δ a : ℝ} (hd : (∫ x, ‖S.indicator f x - g x‖ ∂μ) ≤ d)
    (hδ : 0 ≤ δ) (he : ∀ x, ∑ i, errorWeight i * R.weight i x ≤ δ)
    (p : F → ℝ) (hw : ProbabilityWeights p) (h : F → Z → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks J E)) (ha : 0 ≤ a) :
    jointError p h (rawPair R μ f) abort ≤
      δ + d + smoothingCost (correctRaw R μ g) a +
        (1/2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * a) := by sorry
