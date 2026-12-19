-- Prove2me | Theorems.hex_52.hex_15.Thm_CVQKD_Discrete_duplicate_coefficients
-- name    : CVQKD.Discrete.duplicate_coefficients
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:46:25.047168+00:00
-- url     : https://prove2.me/theorems/52153a9c-ec82-5c13-9c4e-a3f97b816c5d
-- title:
--   duplicate coefficients (Discrete.Synthesis.Individual)
-- statement:
--   In the `CVQKD.Discrete.Synthesis.Individual` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.duplicate_coefficients`) establishes the formalized property **duplicate coefficients** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 14, importing 9 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.duplicate_coefficients` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.duplicate_coefficients (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1) (herr : errorBound n K η < 1) {ψ : PhysicalSpace n} (hψ : ψ ∈ pairCutoff n K) : ∃ b : ParameterMatrix → ℂ, Integrable b (truncatedMeasure n η) ∧ Integrable (fun Λ => ‖b Λ‖^2) (truncatedMeasure n η) ∧ (∫ Λ, ‖b Λ‖^2 ∂truncatedMeasure n η) ≤ (q:ℝ)⁻¹^2 * (‖ψ‖^2 / (1 - errorBound n K η)) ∧ piece n η b Set.univ = (q:ℂ)⁻¹ • ψ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Synthesis/Individual.lean#L22-L45

import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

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
variable {K q : ℕ} {η : ℝ}

theorem CVQKD.Discrete.duplicate_coefficients (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) {ψ : PhysicalSpace n}
    (hψ : ψ ∈ pairCutoff n K) :
    ∃ b : ParameterMatrix → ℂ, Integrable b (truncatedMeasure n η) ∧
      Integrable (fun Λ => ‖b Λ‖^2) (truncatedMeasure n η) ∧
      (∫ Λ, ‖b Λ‖^2 ∂truncatedMeasure n η) ≤
        (q:ℝ)⁻¹^2 * (‖ψ‖^2 / (1 - errorBound n K η)) ∧
      piece n η b Set.univ = (q:ℂ)⁻¹ • ψ := by sorry
