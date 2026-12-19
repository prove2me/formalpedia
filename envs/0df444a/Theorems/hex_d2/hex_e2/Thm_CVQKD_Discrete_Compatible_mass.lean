-- Prove2me | Theorems.hex_d2.hex_e2.Thm_CVQKD_Discrete_Compatible_mass
-- name    : CVQKD.Discrete.Compatible.mass
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:58.583308+00:00
-- url     : https://prove2.me/theorems/d2e24e0c-7fae-55c1-a8cf-ff26df3704c5
-- title:
--   mass (Discrete.Projection.Polar)
-- statement:
--   In the `CVQKD.Discrete.Projection.Polar` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.Compatible.mass`) establishes the formalized property **mass** within the filtered-wave projections, trace bounds, thermal/filter test criteria, and witness extraction framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 3 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Compatible.mass` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.Compatible.mass (h : Compatible x y d) : realTrace y ≤ 2 * realTrace x + 2 * realTrace d`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Projection/Polar.lean#L29-L33

import Definitions.hex_6d.hex_f6.Def_CVQKD_Discrete_Projection_Pair
import Definitions.hex_44.hex_7a.Def_CVQKD_Discrete_Projection_Shrink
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
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Energy
variable {x y d : HermitianTC H}

theorem CVQKD.Discrete.Compatible.mass (h : Compatible x y d) :
    realTrace y ≤ 2 * realTrace x + 2 * realTrace d := by sorry
