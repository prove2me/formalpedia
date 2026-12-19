-- Prove2me | Theorems.hex_4e.hex_b8.Thm_CVQKD_Discrete_split_mass
-- name    : CVQKD.Discrete.split_mass
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:21:07.10946+00:00
-- url     : https://prove2.me/theorems/4eb840f2-f020-5fb4-898b-6e9a163245ef
-- title:
--   split mass (Discrete.Assembly.Mass)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Mass` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.split_mass`) establishes the formalized property **split mass** within the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.split_mass` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.split_mass (d : I → H) (W : J → H →L[ℂ] H) (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) : ∑ j, (∑' i, mass (W j (d i))) = ∑' i, mass (d i)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Mass.lean#L58-L63

import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator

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
omit [CompleteSpace H]

theorem CVQKD.Discrete.split_mass (d : I → H) (W : J → H →L[ℂ] H)
    (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) :
    ∑ j, (∑' i, mass (W j (d i))) = ∑' i, mass (d i) := by sorry
