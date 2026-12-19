-- Prove2me | Theorems.hex_aa.hex_70.Thm_CVQKD_Energy_integrable_opticalDensity_volume
-- name    : CVQKD.Energy.integrable_opticalDensity_volume
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:43.641661+00:00
-- url     : https://prove2.me/theorems/aa70e45e-7434-568b-825d-675498642978
-- title:
--   integrable optical Density volume (Energy.OpticalDensity)
-- statement:
--   In the `CVQKD.Energy.OpticalDensity` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Energy.integrable_opticalDensity_volume`) establishes the formalized property **integrable optical Density volume** within the energy-test bounds and moment controls for continuous-variable optical signals framework.
--
--   Module context: Generic finite-mode optical output fields, with arbitrary separable Eve. The actual optical bra and its full retained resolution are reused. Weighted fields use ordinary volume and the fixed coefficient from Energy.Definitions.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.integrable_opticalDensity_volume` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Energy.integrable_opticalDensity_volume (ρ : HermitianTC (EveSpace (Occupation M) E)) : Integrable (opticalDensity ρ) volume`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Energy/OpticalDensity.lean#L102-L105

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
/-! Generic finite-mode optical output fields, with arbitrary separable Eve.
The actual optical bra and its full retained resolution are reused. Weighted
fields use ordinary volume and the fixed coefficient from Energy.Definitions. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E]

theorem CVQKD.Energy.integrable_opticalDensity_volume (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    Integrable (opticalDensity ρ) volume := by sorry
