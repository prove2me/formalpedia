-- Prove2me | Theorems.hex_da.hex_79.Thm_CVQKD_Heterodyne_abAction_opticalCoherent
-- name    : CVQKD.Heterodyne.abAction_opticalCoherent
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:20.380279+00:00
-- url     : https://prove2.me/theorems/da79e3f5-6032-5bc2-842e-f7bb7d44d8fc
-- title:
--   ab Action optical Coherent (Heterodyne.Covariance)
-- statement:
--   In the `CVQKD.Heterodyne.Covariance` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Heterodyne.abAction_opticalCoherent`) establishes the following result: Exact W_U covariance, retaining both recorded amplitudes and their conjugation convention.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Heterodyne.abAction_opticalCoherent` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Heterodyne.abAction_opticalCoherent (n : ℕ) (U : ModeUnitary n) (x y : Outcome n) : abAction n U (opticalCoherent (recordAmplitude n x y)) = opticalCoherent (recordAmplitude n (outcomeAction n U x) (outcomeAction n U y))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/Covariance.lean#L72-L77

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Actual ordinary-coherent covariance for the physical passive action.
Both honest records transform by U because the second recorded amplitude is
complex conjugated before forming the optical ket. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open Matrix MvPolynomial
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Invariant CVQKD.Purification CVQKD.VirtualSymmetry
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem CVQKD.Heterodyne.abAction_opticalCoherent (n : ℕ) (U : ModeUnitary n) (x y : Outcome n) :
    abAction n U (opticalCoherent (recordAmplitude n x y)) =
      opticalCoherent (recordAmplitude n (outcomeAction n U x) (outcomeAction n U y)) := by sorry
