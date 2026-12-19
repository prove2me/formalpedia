-- Prove2me | Theorems.hex_97.hex_8a.Thm_CVQKD_Discrete_amplitude_density
-- name    : CVQKD.Discrete.amplitude_density
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:15.952025+00:00
-- url     : https://prove2.me/theorems/978a9ddc-443a-572c-984e-94d7c3a93307
-- title:
--   amplitude density (Discrete.Gaussian.Amplitude)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Amplitude` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.amplitude_density`) establishes the formalized property **amplitude density** within the Gaussian-reference amplitude, disturbance, frame, and recovered-state constructions for discrete modulation framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 7 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.amplitude_density` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.amplitude_density [Fintype M] [SeparableSpace E] (ψ : EveSpace (Occupation M) E) : operator (pureEveMarginal ψ) = (amplitude ψ) ∘L adjoint (amplitude ψ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Amplitude.lean#L73-L82

import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_8a.hex_d7.Def_CVQKD_Discrete_Matching_Leakage
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Discrete.amplitude_density [Fintype M] [SeparableSpace E] (ψ : EveSpace (Occupation M) E) :
    operator (pureEveMarginal ψ) = (amplitude ψ) ∘L adjoint (amplitude ψ) := by sorry
