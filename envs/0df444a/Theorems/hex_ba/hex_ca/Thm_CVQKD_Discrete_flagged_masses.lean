-- Prove2me | Theorems.hex_ba.hex_ca.Thm_CVQKD_Discrete_flagged_masses
-- name    : CVQKD.Discrete.flagged_masses
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:29:53.769358+00:00
-- url     : https://prove2.me/theorems/bacae23f-7fdb-52c3-b898-7427d3a517ed
-- title:
--   flagged masses (Discrete.Abort.Flagged)
-- statement:
--   In the `CVQKD.Discrete.Abort.Flagged` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.flagged_masses`) establishes the formalized property **flagged masses** within the flagged real-versus-ideal protocol outputs incorporating abort branches and verification tags framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 7 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.flagged_masses` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.flagged_masses (hp : ProbabilityWeights p) [Nonempty Key] (hBL : ∀ x, (∑ i, B.weight i x) + (∑ a, L.weight a x) = 1) (hi : Integrable f ν) (hq : ∀ᵐ x ∂ν, Positive (f x)) : realTrace (realOutput B L p h f ν) = ∫ x, realTrace (f x) ∂ν ∧ realTrace (idealOutput B L p h f ν) = ∫ x, realTrace (f x) ∂ν`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Abort/Flagged.lean#L55-L72

import Definitions.hex_f5.hex_2f.Def_CVQKD_Discrete_Abort_Flagged
import Definitions.hex_04.hex_f9.Def_CVQKD_Discrete_Abort_Refusal
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}
variable (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)
variable {Z A : Type*} [Fintype Z] [Fintype A]
  (B : FiniteClassicalKernel X ((Z × Z) × J)) (L : FiniteClassicalKernel X A)
  (p : F → ℝ) (h : F → Z → Key) (f : X → HermitianTC E) (ν : Measure X)
variable [SeparableSpace E]

theorem CVQKD.Discrete.flagged_masses (hp : ProbabilityWeights p) [Nonempty Key]
    (hBL : ∀ x, (∑ i, B.weight i x) + (∑ a, L.weight a x) = 1)
    (hi : Integrable f ν) (hq : ∀ᵐ x ∂ν, Positive (f x)) :
    realTrace (realOutput B L p h f ν) = ∫ x, realTrace (f x) ∂ν ∧
    realTrace (idealOutput B L p h f ν) = ∫ x, realTrace (f x) ∂ν := by sorry
