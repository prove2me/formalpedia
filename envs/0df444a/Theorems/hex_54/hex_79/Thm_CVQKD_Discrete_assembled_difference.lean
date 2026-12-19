-- Prove2me | Theorems.hex_54.hex_79.Thm_CVQKD_Discrete_assembled_difference
-- name    : CVQKD.Discrete.assembled_difference
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:03.893818+00:00
-- url     : https://prove2.me/theorems/5479a920-f767-564e-b121-2eb981d98cf7
-- title:
--   assembled difference (Discrete.Assembly.Combined)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Combined` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.assembled_difference`) establishes the formalized property **assembled difference** within the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 11 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.assembled_difference` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.assembled_difference [IsFiniteMeasure μ] {b : X → ℂ} {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G) (j : J) (r : Words n m) : ∀ᵐ y ∂volume, assembled T L U μ b F (y,r) j - assembled T L U μ b G (y,r) j = ∫ x, b x • testedRow T L (U j) (fun x => F x - G x) r y x ∂μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Combined.lean#L48-L58

import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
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
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)
omit [Fintype J]

theorem CVQKD.Discrete.assembled_difference [IsFiniteMeasure μ] {b : X → ℂ}
    {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G)
    (j : J) (r : Words n m) : ∀ᵐ y ∂volume,
      assembled T L U μ b F (y,r) j - assembled T L U μ b G (y,r) j =
        ∫ x, b x • testedRow T L (U j) (fun x => F x - G x) r y x ∂μ := by sorry
