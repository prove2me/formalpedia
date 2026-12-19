-- Prove2me | Theorems.hex_93.hex_43.Thm_CVQKD_Resolution_finiteProjectedResolution_of_sectorIntegral
-- name    : CVQKD.Resolution.finiteProjectedResolution_of_sectorIntegral
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:32.169212+00:00
-- url     : https://prove2.me/theorems/934317dc-908b-516d-ab46-05c0c374d216
-- title:
--   finite Projected Resolution of sector Integral (Resolution.FiniteAssembly)
-- statement:
--   In the `CVQKD.Resolution.FiniteAssembly` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.finiteProjectedResolution_of_sectorIntegral`) establishes the following result: Finite assembly with the exact sector identity as an explicit premise.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 7 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.finiteProjectedResolution_of_sectorIntegral` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.finiteProjectedResolution_of_sectorIntegral (n : ℕ) (hn : 4 ≤ n) (hsector : ∀ (k l : ℕ) (u v : PhysicalSpace n), u ∈ pairSector n k → v ∈ pairSector n l → (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) = if k = l then inner ℂ u v else 0) (K : ℕ) (u v : PhysicalSpace n) (hu : u ∈ pairCutoff n K) (hv : v ∈ pairCutoff n K) : Integrable (fun A => inner ℂ u (normalizedCutoff n K A)...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/FiniteAssembly.lean#L37-L70

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexOrder CVQKD.Resolution ComplexConjugate
open MeasureTheory
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.finiteProjectedResolution_of_sectorIntegral (n : ℕ) (hn : 4 ≤ n)
    (hsector : ∀ (k l : ℕ) (u v : PhysicalSpace n),
      u ∈ pairSector n k → v ∈ pairSector n l →
        (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) =
          if k = l then inner ℂ u v else 0)
    (K : ℕ) (u v : PhysicalSpace n) (hu : u ∈ pairCutoff n K) (hv : v ∈ pairCutoff n K) :
    Integrable (fun A => inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v) (manuscriptMeasure n) ∧
    (∫ A, inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v ∂manuscriptMeasure n) = inner ℂ u v := by sorry
