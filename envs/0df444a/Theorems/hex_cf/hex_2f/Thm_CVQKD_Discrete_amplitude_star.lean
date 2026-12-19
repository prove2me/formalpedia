-- Prove2me | Theorems.hex_cf.hex_2f.Thm_CVQKD_Discrete_amplitude_star
-- name    : CVQKD.Discrete.amplitude_star
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:30.619295+00:00
-- url     : https://prove2.me/theorems/cf2fa4ed-b266-5e56-8783-2ea2804313ec
-- title:
--   amplitude star (Discrete.Gaussian.Sampled)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Sampled` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.amplitude_star`) establishes the following result: Entrywise conjugation turns a ket in Alice's physical space into the input column for the conditional amplitude.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.amplitude_star` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.amplitude_star (ψ : EveSpace (Occupation M) H) (v : Space M) : amplitude ψ (star v) = eveBra v ψ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Sampled.lean#L15-L27

import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {m n : ℕ} {M H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem CVQKD.Discrete.amplitude_star (ψ : EveSpace (Occupation M) H) (v : Space M) :
    amplitude ψ (star v) = eveBra v ψ := by sorry
