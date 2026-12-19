-- Prove2me | Theorems.hex_87.hex_d4.Thm_CVQKD_Resolution_normalizedCutoff_inner_sector
-- name    : CVQKD.Resolution.normalizedCutoff_inner_sector
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:04.125564+00:00
-- url     : https://prove2.me/theorems/87d45878-2114-5190-905a-648750e5182b
-- title:
--   normalized Cutoff inner sector (Resolution.SectorProjection)
-- statement:
--   In the `CVQKD.Resolution.SectorProjection` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.normalizedCutoff_inner_sector`) establishes the formalized property **normalized Cutoff inner sector** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.normalizedCutoff_inner_sector` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.normalizedCutoff_inner_sector (n K k : ℕ) (A : ParameterMatrix) (hk : k ≤ K) (u : PhysicalSpace n) (hu : u ∈ pairSector n k) : inner ℂ (normalizedCutoff n K A) u = inner ℂ (normalizedSector n k A) u`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/SectorProjection.lean#L92-L101

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexOrder
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.normalizedCutoff_inner_sector (n K k : ℕ) (A : ParameterMatrix)
    (hk : k ≤ K) (u : PhysicalSpace n) (hu : u ∈ pairSector n k) :
    inner ℂ (normalizedCutoff n K A) u = inner ℂ (normalizedSector n k A) u := by sorry
