-- Prove2me | Theorems.hex_4f.hex_cc.Thm_CVQKD_Discrete_joint_rows
-- name    : CVQKD.Discrete.joint_rows
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:30:45.026878+00:00
-- url     : https://prove2.me/theorems/4fcc4dd4-56e6-5294-b7ef-b10e0cd91c80
-- title:
--   joint rows (Discrete.Covariance.Columns)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Columns` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.joint_rows`) establishes the formalized property **joint rows** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 6 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.joint_rows` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.joint_rows {B K : Type*} (d : HilbertBasis K ℂ G) (b : HilbertBasis B ℂ H) (k : I → B) (hk : Function.Injective k) (s : I → ℝ) (hs : ∀ i, 0 < s i) (hu : ∀ i, S (b (k i)) = (s i:ℂ) • b (k i)) (hz : ∀ r, r ∉ Set.range k → S (b r) = 0) (hsup : ∀ r, S (b r) = 0 → ∀ v, inner ℂ (b r) (A v) = 0) {ρ : HermitianTC H} (hρ : operator ρ = A ∘L adjoint A) (q : J → ℝ) (hq : ∀ j, 0 < q j) (e : J → H) (he :...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Columns.lean#L105-L132

import Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
import Definitions.hex_6b.hex_d2.Def_CVQKD_Discrete_Covariance_Columns
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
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
variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem CVQKD.Discrete.joint_rows {B K : Type*} (d : HilbertBasis K ℂ G) (b : HilbertBasis B ℂ H)
    (k : I → B) (hk : Function.Injective k) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hu : ∀ i, S (b (k i)) = (s i:ℂ) • b (k i))
    (hz : ∀ r, r ∉ Set.range k → S (b r) = 0)
    (hsup : ∀ r, S (b r) = 0 → ∀ v, inner ℂ (b r) (A v) = 0)
    {ρ : HermitianTC H} (hρ : operator ρ = A ∘L adjoint A)
    (q : J → ℝ) (hq : ∀ j, 0 < q j) (e : J → H)
    (he : ∀ j, operator ρ (e j) = (q j:ℂ) • e j)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    (∑' a, ENNReal.ofReal (‖(jointAmplitude hS A - A) (d a)‖^2)) ≤
      ∑' i, ∑' j, ENNReal.ofReal ((q j / s i)^x *
        (q j * ‖inner ℂ (e j) (b (k i))‖^2)) := by sorry
