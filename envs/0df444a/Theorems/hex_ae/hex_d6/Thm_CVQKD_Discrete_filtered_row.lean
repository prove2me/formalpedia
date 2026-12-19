-- Prove2me | Theorems.hex_ae.hex_d6.Thm_CVQKD_Discrete_filtered_row
-- name    : CVQKD.Discrete.filtered_row
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:21:53.62829+00:00
-- url     : https://prove2.me/theorems/aed611c5-c2b1-5f34-986a-67669c9e5827
-- title:
--   filtered row (Discrete.Assembly.Wave)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Wave` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.filtered_row`) establishes the formalized property **filtered row** within the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 12 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.filtered_row` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.filtered_row (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n) (j : J) (r : Words n m) (y : Outcome n) : rotatedRow L (U j) (filteredWave n R Λ) r y = bobFactor Λ y • filteredSample hΛ hn hR L U y j r`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Wave.lean#L66-L74

import Definitions.hex_ae.hex_4f.Def_CVQKD_Discrete_Assembly_Order
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
  {R : ℝ} (hR : 0 < R)
omit [Fintype J]
include hΛ hn hR

theorem CVQKD.Discrete.filtered_row (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)
    (j : J) (r : Words n m) (y : Outcome n) :
    rotatedRow L (U j) (filteredWave n R Λ) r y =
      bobFactor Λ y • filteredSample hΛ hn hR L U y j r := by sorry
