-- Prove2me | Theorems.hex_4b.hex_78.Thm_CVQKD_Resolution_normalizedCoherent_physicalProjection
-- name    : CVQKD.Resolution.normalizedCoherent_physicalProjection
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:32.097771+00:00
-- url     : https://prove2.me/theorems/4b78ac34-0d21-5be6-8437-17644e269a78
-- title:
--   normalized Coherent physical Projection (Resolution.SectorProjection)
-- statement:
--   In the `CVQKD.Resolution.SectorProjection` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.normalizedCoherent_physicalProjection`) establishes the formalized property **normalized Coherent physical Projection** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 7 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.normalizedCoherent_physicalProjection` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.normalizedCoherent_physicalProjection (n : ℕ) (hn : 0 < n) (A : ParameterMatrix) (hA : A ∈ matrixBall) (k : ℕ) : occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k) (normalizedCoherent n A) = normalizedSector n k A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/SectorProjection.lean#L50-L56

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexOrder
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.normalizedCoherent_physicalProjection (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) (k : ℕ) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k)
      (normalizedCoherent n A) = normalizedSector n k A := by sorry
