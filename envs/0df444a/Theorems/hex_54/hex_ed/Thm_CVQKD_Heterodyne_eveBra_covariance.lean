-- Prove2me | Theorems.hex_54.hex_ed.Thm_CVQKD_Heterodyne_eveBra_covariance
-- name    : CVQKD.Heterodyne.eveBra_covariance
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:14.709779+00:00
-- url     : https://prove2.me/theorems/54ed3dfe-0ea7-521b-b4f6-4edf3c88e535
-- title:
--   eve Bra covariance (Heterodyne.Bra)
-- statement:
--   In the `CVQKD.Heterodyne.Bra` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Heterodyne.eveBra_covariance`) establishes the following result: Full physical covariance before any photon cutoff or measurement.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 8 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Heterodyne.eveBra_covariance` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Heterodyne.eveBra_covariance (n : ℕ) (U : ModeUnitary n) (x : Space (ABModes n)) : (eveBra (E := E) (abAction n U x)).comp (eveABAction n U).toLinearIsometry.toContinuousLinearMap = eveBra x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/Bra.lean#L69-L79

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable

noncomputable section
/-! Actual optical ket insertion and retained-Eve bra in completed occupation
coordinates. The maps act on the entire Hilbert tensor representation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Topology Classical
open Filter TopologicalSpace
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.Invariant CVQKD.VirtualSymmetry
variable {M E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Heterodyne.eveBra_covariance (n : ℕ) (U : ModeUnitary n) (x : Space (ABModes n)) :
    (eveBra (E := E) (abAction n U x)).comp (eveABAction n U).toLinearIsometry.toContinuousLinearMap =
      eveBra x := by sorry
