-- Prove2me | Theorems.hex_5f.hex_3e.Thm_CVQKD_Energy_exponentialCoeff_real_smul
-- name    : CVQKD.Energy.exponentialCoeff_real_smul
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:08.891459+00:00
-- url     : https://prove2.me/theorems/5f3ef1a5-3977-5a00-a079-2b194d831a71
-- title:
--   exponential Coeff real smul (Energy.OpticalMoments)
-- statement:
--   In the `CVQKD.Energy.OpticalMoments` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Energy.exponentialCoeff_real_smul`) establishes the formalized property **exponential Coeff real smul** within the energy-test bounds and moment controls for continuous-variable optical signals framework.
--
--   Module context: Exact ball moments of the already constructed ordinary optical occupation coefficients. Polar disintegration reduces the radial integral to Gamma; the existing full optical moments fix every angular factor, including zero off-diagonal factors.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.exponentialCoeff_real_smul` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Energy.exponentialCoeff_real_smul (r : ℝ) (α : Amplitudes M) (d : Occupation M) : exponentialCoeff (r • α) d = (r ^ d.degree : ℝ) • exponentialCoeff α d`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Energy/OpticalMoments.lean#L22-L28

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
/-! Exact ball moments of the already constructed ordinary optical occupation
coefficients. Polar disintegration reduces the radial integral to Gamma;
the existing full optical moments fix every angular factor, including zero
off-diagonal factors. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M]
omit [DecidableEq M]

theorem CVQKD.Energy.exponentialCoeff_real_smul (r : ℝ) (α : Amplitudes M) (d : Occupation M) :
    exponentialCoeff (r • α) d = (r ^ d.degree : ℝ) • exponentialCoeff α d := by sorry
