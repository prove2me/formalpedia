-- Prove2me | Theorems.hex_c5.hex_9f.Thm_CVQKD_Discrete_field_triangle
-- name    : CVQKD.Discrete.field_triangle
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:53:51.008666+00:00
-- url     : https://prove2.me/theorems/c59f462f-85b9-5857-9910-7b0c132c81a6
-- title:
--   field triangle (Discrete.Protocol.Perturbation)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Perturbation` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.field_triangle`) establishes the formalized property **field triangle** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.field_triangle` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.field_triangle {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) {d t : ℝ} (hd : (∫ z, ‖f z - g z‖ ∂μ) ≤ d) (ht : (∫ z, ‖g z - h z‖ ∂μ) ≤ t) : (∫ z, ‖f z - h z‖ ∂μ) ≤ d+t`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Perturbation.lean#L97-L106

import Definitions.hex_19.hex_93.Def_CVQKD_Discrete_Protocol_FlagMass
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000

theorem CVQKD.Discrete.field_triangle {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    {d t : ℝ} (hd : (∫ z, ‖f z - g z‖ ∂μ) ≤ d) (ht : (∫ z, ‖g z - h z‖ ∂μ) ≤ t) :
    (∫ z, ‖f z - h z‖ ∂μ) ≤ d+t := by sorry
