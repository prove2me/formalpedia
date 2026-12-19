-- Prove2me | Theorems.hex_d2.hex_76.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_comp
-- name    : CVQKD.TraceClass.HermitianTC.densityIntegral_comp
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:57.225562+00:00
-- url     : https://prove2.me/theorems/d2767a97-b179-55cd-acbf-e592574eb1a4
-- title:
--   density Integral comp (TraceClass.FiniteImageIntegral)
-- statement:
--   In the `CVQKD.TraceClass.FiniteImageIntegral` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.TraceClass.HermitianTC.densityIntegral_comp`) establishes the following result: Integral interchange uses completeness of the source and of ambient operators only. The target trace-class space need not be assumed complete.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.densityIntegral_comp` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.TraceClass.HermitianTC.densityIntegral_comp [CompleteSpace V] [SeparableSpace H] (Φ : V →L[ℝ] HermitianTC H) {f : X → V} (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (Φ (f x))) : densityIntegral (fun x => Φ (f x)) μ = Φ (∫ x, f x ∂μ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/FiniteImageIntegral.lean#L45-L53

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
/-! Integration of fields obtained from complete finite input spaces by
continuous linear maps into the actual Hermitian trace class. The integral is
computed in the complete ambient operator space and identified by injectivity;
no completeness of the infinite-dimensional trace-class type is assumed.
Finite dimensionality concerns a linear span of operators, never their ranks
or the dimension of an adversarial output Hilbert space. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {X Y V H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.TraceClass.HermitianTC.densityIntegral_comp [CompleteSpace V] [SeparableSpace H]
    (Φ : V →L[ℝ] HermitianTC H) {f : X → V} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (Φ (f x))) :
    densityIntegral (fun x => Φ (f x)) μ = Φ (∫ x, f x ∂μ) := by sorry
