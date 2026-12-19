-- Prove2me | Theorems.hex_8c.hex_8c.Thm_CVQKD_Discrete_RadialExpansion_integral
-- name    : CVQKD.Discrete.RadialExpansion.integral
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:46:51.602665+00:00
-- url     : https://prove2.me/theorems/8c8cdff9-c7e8-5483-9742-fb9982186f9d
-- title:
--   integral (Discrete.Synthesis.Integrate)
-- statement:
--   In the `CVQKD.Discrete.Synthesis.Integrate` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.RadialExpansion.integral`) establishes the formalized property **integral** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 10 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.RadialExpansion.integral` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.RadialExpansion.integral (h : RadialExpansion n η g ψ) (hn : 0 < n) (h1 : η < 1) (S : Set ParameterMatrix) : Integrable (fun Λ => radialAmplitude g Λ • radialVector n g Λ) (truncatedMeasure n η) ∧ (∫ Λ in S, radialAmplitude g Λ • radialVector n g Λ ∂truncatedMeasure n η) = copyPiece n η g S`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Synthesis/Integrate.lean#L53-L71

import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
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
variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

theorem CVQKD.Discrete.RadialExpansion.integral (h : RadialExpansion n η g ψ) (hn : 0 < n) (h1 : η < 1)
    (S : Set ParameterMatrix) :
    Integrable (fun Λ => radialAmplitude g Λ • radialVector n g Λ) (truncatedMeasure n η) ∧
    (∫ Λ in S, radialAmplitude g Λ • radialVector n g Λ ∂truncatedMeasure n η) =
      copyPiece n η g S := by sorry
