-- Prove2me | Theorems.hex_69.hex_75.Thm_CVQKD_Discrete_scaled_coefficients
-- name    : CVQKD.Discrete.scaled_coefficients
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:44:40.017386+00:00
-- url     : https://prove2.me/theorems/6975547d-6d8e-5647-b6df-9584a8531632
-- title:
--   scaled coefficients (Discrete.Synthesis.Weight)
-- statement:
--   In the `CVQKD.Discrete.Synthesis.Weight` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.scaled_coefficients`) establishes the formalized property **scaled coefficients** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 13, importing 7 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.scaled_coefficients` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.scaled_coefficients (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1) (herr : errorBound n K η < 1) {v : PhysicalSpace n} (hv : v ∈ pairCutoff n K) : (∫ X, ‖expansionCoeff v X‖ ^ 2 ∂truncatedMeasure n η) ≤ ‖truncatedOperator n η v‖^2 / (1 - errorBound n K η)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Synthesis/Weight.lean#L21-L39

import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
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
open CVQKD.Invariant
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K q : ℕ} {η : ℝ}

theorem CVQKD.Discrete.scaled_coefficients (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) {v : PhysicalSpace n} (hv : v ∈ pairCutoff n K) :
    (∫ X, ‖expansionCoeff v X‖ ^ 2 ∂truncatedMeasure n η) ≤
      ‖truncatedOperator n η v‖^2 / (1 - errorBound n K η) := by sorry
