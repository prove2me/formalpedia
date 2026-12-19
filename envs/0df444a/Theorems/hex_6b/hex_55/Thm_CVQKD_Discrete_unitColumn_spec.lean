-- Prove2me | Theorems.hex_6b.hex_55.Thm_CVQKD_Discrete_unitColumn_spec
-- name    : CVQKD.Discrete.unitColumn_spec
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:30:44.184281+00:00
-- url     : https://prove2.me/theorems/6b55784c-9ae8-516e-902b-1b1f7fcff9b5
-- title:
--   unit Column spec (Discrete.Covariance.Columns)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Columns` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.unitColumn_spec`) establishes the formalized property **unit Column spec** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 5 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.unitColumn_spec` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.unitColumn_spec (p : I → ℝ) (v : I → H) (T : HermitianTC H) (hp : ∀ i, 0 ≤ p i) (hg : ∀ i j, inner ℂ (v i) (v j) = if i = j then (p i : ℂ) else 0) (hs : HasSum (fun i => rankOneHermitian (v i)) T) : let e := unitColumn p v Orthonormal ℂ e ∧ (∀ i, operator T (e i) = (p i.val : ℂ) • e i) ∧ HasSum (fun i => p i.val • rankOneHermitian (e i)) T`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Columns.lean#L23-L67

import Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
import Definitions.hex_6b.hex_d2.Def_CVQKD_Discrete_Covariance_Columns
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

theorem CVQKD.Discrete.unitColumn_spec
    (p : I → ℝ) (v : I → H) (T : HermitianTC H) (hp : ∀ i, 0 ≤ p i)
    (hg : ∀ i j, inner ℂ (v i) (v j) = if i = j then (p i : ℂ) else 0)
    (hs : HasSum (fun i => rankOneHermitian (v i)) T) :
    let e := unitColumn p v
    Orthonormal ℂ e ∧
      (∀ i, operator T (e i) = (p i.val : ℂ) • e i) ∧
      HasSum (fun i => p i.val • rankOneHermitian (e i)) T := by sorry
