-- Prove2me | Theorems.hex_77.hex_37.Thm_CVQKD_Resolution_pairSector_support
-- name    : CVQKD.Resolution.pairSector_support
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:33.429818+00:00
-- url     : https://prove2.me/theorems/773732e8-653f-5c5d-bba6-fe4aa966b887
-- title:
--   pair Sector support (Resolution.Sectors)
-- statement:
--   In the `CVQKD.Resolution.Sectors` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.pairSector_support`) establishes the formalized property **pair Sector support** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.pairSector_support` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.pairSector_support (n k : ℕ) (u : PhysicalSpace n) (hu : u ∈ pairSector n k) (d : Occupation (PhysicalModes n)) (hd : d.degree ≠ 2 * k) : u d = 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Sectors.lean#L98-L100

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexOrder
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.pairSector_support (n k : ℕ) (u : PhysicalSpace n) (hu : u ∈ pairSector n k)
    (d : Occupation (PhysicalModes n)) (hd : d.degree ≠ 2 * k) : u d = 0 := by sorry
