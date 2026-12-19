-- Prove2me | Theorems.hex_da.hex_3e.Thm_CVQKD_Discrete_RadialExpansion_combine
-- name    : CVQKD.Discrete.RadialExpansion.combine
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:30.226209+00:00
-- url     : https://prove2.me/theorems/da3e9de1-012f-5c9a-90e0-ca74eb692aa5
-- title:
--   combine (Discrete.Refined.Partition)
-- statement:
--   In the `CVQKD.Discrete.Refined.Partition` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.RadialExpansion.combine`) establishes the formalized property **combine** within the refined radial-copy coupling and end-to-end finite-key discrete-modulation CVQKD security theorems framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 14 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.RadialExpansion.combine` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.RadialExpansion.combine (h : RadialExpansion n η g ψ) (hn : 4 ≤ n) (hj : 0 < j) (h0 : 0 < η) (h1 : η < 1) (u v : ℝ) {δ : ℝ} (hd : 0 ≤ δ) (L : Levels m →L[ℂ] Levels m) {S : Set ParameterMatrix} (hS : MeasurableSet S) : Real.sqrt ((j * (Real.exp (-u) + Real.exp (-v))) * ∫ Λ in S, radialEnergy g Λ ∂truncatedMeasure n η) + Real.sqrt (keptCost n η g Sᶜ * (frameConstant n L * δ)) ≤ Real.sqrt (radi...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Refined/Partition.lean#L38-L60

import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_1d.hex_2c.Def_CVQKD_Discrete_Contracted_Coefficients
import Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
import Definitions.hex_72.hex_18.Def_CVQKD_Discrete_Correction_Box
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6a.hex_d2.Def_CVQKD_Discrete_Refined_Partition
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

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
variable {K j : ℕ} {η : ℝ} {g : ArrayCoeff K j} {ψ : Joint n (CanonicalCopy n)}

theorem CVQKD.Discrete.RadialExpansion.combine (h : RadialExpansion n η g ψ) (hn : 4 ≤ n) (hj : 0 < j)
    (h0 : 0 < η) (h1 : η < 1) (u v : ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (L : Levels m →L[ℂ] Levels m) {S : Set ParameterMatrix} (hS : MeasurableSet S) :
    Real.sqrt ((j * (Real.exp (-u) + Real.exp (-v))) *
      ∫ Λ in S, radialEnergy g Λ ∂truncatedMeasure n η) +
    Real.sqrt (keptCost n η g Sᶜ * (frameConstant n L * δ)) ≤
      Real.sqrt (radialError n K j η u v δ L) := by sorry
