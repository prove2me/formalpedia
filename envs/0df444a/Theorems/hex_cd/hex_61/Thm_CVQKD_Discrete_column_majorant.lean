-- Prove2me | Theorems.hex_cd.hex_61.Thm_CVQKD_Discrete_column_majorant
-- name    : CVQKD.Discrete.column_majorant
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:31:17.845383+00:00
-- url     : https://prove2.me/theorems/cd611549-0e72-591f-b6a0-5b7bbe9b6e98
-- title:
--   column majorant (Discrete.Covariance.Moment)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Moment` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.column_majorant`) establishes the formalized property **column majorant** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 14 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.column_majorant` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.column_majorant {B : Type*} (d : HilbertBasis B ℂ (Space (Fin n))) {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hx' : x ≤ 2) (p : I → ℝ) (v : I → CanonicalCopy n) (q : J → ℝ) (w : Outcome n → J → CanonicalCopy n) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hpg : ∀ i j, inner ℂ (v i) (v j) = if i = j then (p i : ℂ) else 0) (hqg : ∀ y i j, inner ℂ (w y i) (w y j) = if i = j then (q i : ℂ) else 0) (ht : H...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Moment.lean#L32-L68

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_6b.hex_d2.Def_CVQKD_Discrete_Covariance_Columns
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ hn

theorem CVQKD.Discrete.column_majorant {B : Type*} (d : HilbertBasis B ℂ (Space (Fin n)))
    {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hx' : x ≤ 2)
    (p : I → ℝ) (v : I → CanonicalCopy n)
    (q : J → ℝ) (w : Outcome n → J → CanonicalCopy n)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hpg : ∀ i j, inner ℂ (v i) (v j) = if i = j then (p i : ℂ) else 0)
    (hqg : ∀ y i j, inner ℂ (w y i) (w y j) = if i = j then (q i : ℂ) else 0)
    (ht : HasSum (fun i => rankOneHermitian (v i)) (eveMarginal n Λ))
    (hz : ∀ y, HasSum (fun j => rankOneHermitian (w y j)) (bobConditional n Λ y)) :
    filterCost hn hΛ hR d ≤ ∫⁻ y : Outcome n,
      ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
      ∑' i, ∑' j, ENNReal.ofReal (columnMoment R x p v q (w y) i j) := by sorry
