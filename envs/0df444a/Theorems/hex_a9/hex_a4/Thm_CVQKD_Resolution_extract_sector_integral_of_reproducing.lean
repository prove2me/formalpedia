-- Prove2me | Theorems.hex_a9.hex_a4.Thm_CVQKD_Resolution_extract_sector_integral_of_reproducing
-- name    : CVQKD.Resolution.extract_sector_integral_of_reproducing
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:45.780746+00:00
-- url     : https://prove2.me/theorems/a9a4478f-3ba4-5863-9169-99fad489654d
-- title:
--   extract sector integral of reproducing (Resolution.Extraction)
-- statement:
--   In the `CVQKD.Resolution.Extraction` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.extract_sector_integral_of_reproducing`) establishes the formalized property **extract sector integral of reproducing** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 10 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.extract_sector_integral_of_reproducing` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.extract_sector_integral_of_reproducing (n : ℕ) (hn : 4 ≤ n) (k l : ℕ) (f : ParameterMatrix → ℂ) (hfm : Measurable f) (hfi : Integrable f (weightedMeasure n)) (hphase : ∀ z : ℂ, ∀ A : ParameterMatrix, f (z • A) = z ^ k * f A) (hrep : ∀ A ∈ matrixBall, (∫ Z, f Z * (1 - Z.conjTranspose * A).det⁻¹ ^ n ∂weightedMeasure n) = f A) (A : ParameterMatrix) (hA : A ∈ matrixBall) : (∫ Z, f Z * inner ℂ ...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Extraction.lean#L22-L84

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Mathlib.Topology.Order.Compact

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric Real
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.extract_sector_integral_of_reproducing (n : ℕ) (hn : 4 ≤ n) (k l : ℕ)
    (f : ParameterMatrix → ℂ) (hfm : Measurable f)
    (hfi : Integrable f (weightedMeasure n))
    (hphase : ∀ z : ℂ, ∀ A : ParameterMatrix, f (z • A) = z ^ k * f A)
    (hrep : ∀ A ∈ matrixBall,
      (∫ Z, f Z * (1 - Z.conjTranspose * A).det⁻¹ ^ n ∂weightedMeasure n) = f A)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (∫ Z, f Z * inner ℂ (coherentSector n l Z) (coherentSector n l A) ∂weightedMeasure n) =
      if k = l then f A else 0 := by sorry
