-- Prove2me | Theorems.hex_6c.hex_c8.Thm_CVQKD_Discrete_normalized_integral
-- name    : CVQKD.Discrete.normalized_integral
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:26.890026+00:00
-- url     : https://prove2.me/theorems/6cc8c772-4dea-5937-a116-04792be9b411
-- title:
--   normalized integral (Discrete.Assembly.Coefficient)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Coefficient` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.normalized_integral`) establishes the formalized property **normalized integral** within the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.normalized_integral` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.normalized_integral (b : ParameterMatrix → ℂ) (f : ParameterMatrix → H) (G : Set ParameterMatrix) (hg : MeasurableSet G) : (∫ Λ, rescaled n η b Λ • G.indicator f Λ ∂normalizedMeasure n η) = ∫ Λ in G, b Λ • f Λ ∂truncatedMeasure n η`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Coefficient.lean#L51-L64

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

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
variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1
omit [CompleteSpace H]

theorem CVQKD.Discrete.normalized_integral (b : ParameterMatrix → ℂ) (f : ParameterMatrix → H)
    (G : Set ParameterMatrix) (hg : MeasurableSet G) :
    (∫ Λ, rescaled n η b Λ • G.indicator f Λ ∂normalizedMeasure n η) =
      ∫ Λ in G, b Λ • f Λ ∂truncatedMeasure n η := by sorry
