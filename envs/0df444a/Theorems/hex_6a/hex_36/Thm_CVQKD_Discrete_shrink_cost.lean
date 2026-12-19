-- Prove2me | Theorems.hex_6a.hex_36.Thm_CVQKD_Discrete_shrink_cost
-- name    : CVQKD.Discrete.shrink_cost
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:56.845476+00:00
-- url     : https://prove2.me/theorems/6a367b28-f108-542a-8568-d93cfc5692ce
-- title:
--   shrink cost (Discrete.Projection.Shrink)
-- statement:
--   In the `CVQKD.Discrete.Projection.Shrink` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.shrink_cost`) establishes the formalized property **shrink cost** within the filtered-wave projections, trace bounds, thermal/filter test criteria, and witness extraction framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.shrink_cost` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.shrink_cost {x y d : ℝ} (hd : 0 ≤ d) : let a := shrink x let b := shrink y a*b*d + a*(a-b)*x + b*(b-a)*y ≤ d`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Projection/Shrink.lean#L39-L55

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_44.hex_7a.Def_CVQKD_Discrete_Projection_Shrink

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

theorem CVQKD.Discrete.shrink_cost {x y d : ℝ} (hd : 0 ≤ d) :
    let a := shrink x
    let b := shrink y
    a*b*d + a*(a-b)*x + b*(b-a)*y ≤ d := by sorry
