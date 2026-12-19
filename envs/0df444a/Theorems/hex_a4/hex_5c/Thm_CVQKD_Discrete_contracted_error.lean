-- Prove2me | Theorems.hex_a4.hex_5c.Thm_CVQKD_Discrete_contracted_error
-- name    : CVQKD.Discrete.contracted_error
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:07.753013+00:00
-- url     : https://prove2.me/theorems/a45c9e2c-2cbc-5493-a680-4f305632206e
-- title:
--   contracted error (Discrete.Contracted.Damage)
-- statement:
--   In the `CVQKD.Discrete.Contracted.Damage` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.contracted_error`) establishes the formalized property **contracted error** within the radial-copy contraction operators, radial budgets, and contracted trace-distance bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 14, importing 15 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.contracted_error` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.contracted_error (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n) (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n) (G : Set ParameterMatrix) {Λ : ParameterMatrix} (hb : ‖B Λ‖ ≤ 1) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n) {R : ℝ} (hR : 0 < R) {δ : ℝ} (W : J → CanonicalCopy n →L[ℂ] CanonicalCopy n) (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2) (hf : Λ ∈ G → filterCost hn hΛ ...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Contracted/Damage.lean#L19-L47

import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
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

theorem CVQKD.Discrete.contracted_error (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)
    (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Set ParameterMatrix) {Λ : ParameterMatrix} (hb : ‖B Λ‖ ≤ 1)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {δ : ℝ} (W : J → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2)
    (hf : Λ ∈ G → filterCost hn hΛ hR (chosenBasis (Space (Fin n))) ≤ ENNReal.ofReal δ) :
    (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j
      (rotatedRow L (U j) (G.indicator (contractWave B (originalWave n)) Λ -
        G.indicator (contractWave B (filteredWave n R)) Λ) r y))) ≤
          ENNReal.ofReal (Real.pi^n * (frameConstant n L * δ)) := by sorry
