-- Prove2me | Theorems.hex_8c.hex_67.Thm_CVQKD_Discrete_bobFilter_joint
-- name    : CVQKD.Discrete.bobFilter_joint
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:24:29.888356+00:00
-- url     : https://prove2.me/theorems/8c6714f8-25fd-5ff3-81fd-0655f03256d7
-- title:
--   bob Filter joint (Discrete.Gaussian.Family)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Family` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.bobFilter_joint`) establishes the following result: Joint measurability on the parameter and Bob outcome space, for a variable positive threshold. The zero fallback affects a null set.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 9, importing 11 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.bobFilter_joint` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.bobFilter_joint {R : ParameterMatrix → ℝ} (hr : AEStronglyMeasurable R (normalizedMeasure n η)) (hr0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < R Λ) : AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => if h : (R p.1 • operator (eveMarginal n p.1)).IsPositive then jointAmplitude h (bobAmplitude n p.1 p.2) else 0) ((normalizedMeasure n η).prod volume)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Family.lean#L83-L99

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open MeasureTheory.Measure
open CVQKD
open CVQKD.Discrete
variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {S : X → H →L[ℂ] H} {A : X → G →L[ℂ] H}
variable {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1

theorem CVQKD.Discrete.bobFilter_joint {R : ParameterMatrix → ℝ}
    (hr : AEStronglyMeasurable R (normalizedMeasure n η))
    (hr0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < R Λ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n =>
      if h : (R p.1 • operator (eveMarginal n p.1)).IsPositive then
        jointAmplitude h (bobAmplitude n p.1 p.2) else 0)
      ((normalizedMeasure n η).prod volume) := by sorry
