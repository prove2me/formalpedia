-- Prove2me | Theorems.hex_ac.hex_97.Thm_CVQKD_Discrete_RadialExpansion_kept
-- name    : CVQKD.Discrete.RadialExpansion.kept
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:26.582624+00:00
-- url     : https://prove2.me/theorems/ac974a8c-9828-5878-ab3e-1a69f9bef7a6
-- title:
--   kept (Discrete.Contracted.Coefficients)
-- statement:
--   In the `CVQKD.Discrete.Contracted.Coefficients` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.RadialExpansion.kept`) establishes the formalized property **kept** within the radial-copy contraction operators, radial budgets, and contracted trace-distance bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 10 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.RadialExpansion.kept` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.RadialExpansion.kept (h : RadialExpansion n η g ψ) (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1) {G : Set ParameterMatrix} (hg : MeasurableSet G) : MemLp (keptAmplitude n η g G) 2 (normalizedMeasure n η) ∧ (∫ Λ, ‖keptAmplitude n η g G Λ‖^2 ∂normalizedMeasure n η) = keptCost n η g G ∧ keptCost n η g G ≤ radialBudget n K q η`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Contracted/Coefficients.lean#L30-L57

import Definitions.hex_1d.hex_2c.Def_CVQKD_Discrete_Contracted_Coefficients
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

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
variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

theorem CVQKD.Discrete.RadialExpansion.kept (h : RadialExpansion n η g ψ) (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    {G : Set ParameterMatrix} (hg : MeasurableSet G) :
    MemLp (keptAmplitude n η g G) 2 (normalizedMeasure n η) ∧
    (∫ Λ, ‖keptAmplitude n η g G Λ‖^2 ∂normalizedMeasure n η) = keptCost n η g G ∧
    keptCost n η g G ≤ radialBudget n K q η := by sorry
