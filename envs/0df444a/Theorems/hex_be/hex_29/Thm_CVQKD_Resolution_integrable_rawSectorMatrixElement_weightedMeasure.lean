-- Prove2me | Theorems.hex_be.hex_29.Thm_CVQKD_Resolution_integrable_rawSectorMatrixElement_weightedMeasure
-- name    : CVQKD.Resolution.integrable_rawSectorMatrixElement_weightedMeasure
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:06.82327+00:00
-- url     : https://prove2.me/theorems/be297a34-d34b-587c-b1e0-c87a2ae7ed91
-- title:
--   integrable raw Sector Matrix Element weighted Measure (Resolution.WeightedMeasure)
-- statement:
--   In the `CVQKD.Resolution.WeightedMeasure` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.integrable_rawSectorMatrixElement_weightedMeasure`) establishes the formalized property **integrable raw Sector Matrix Element weighted Measure** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 7 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.integrable_rawSectorMatrixElement_weightedMeasure` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.integrable_rawSectorMatrixElement_weightedMeasure {n : ℕ} (hn : 4 ≤ n) (k l : ℕ) (u v : PhysicalSpace n) : Integrable (rawSectorMatrixElement n k l u v) (weightedMeasure n)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/WeightedMeasure.lean#L49-L59

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.integrable_rawSectorMatrixElement_weightedMeasure {n : ℕ} (hn : 4 ≤ n)
    (k l : ℕ) (u v : PhysicalSpace n) :
    Integrable (rawSectorMatrixElement n k l u v) (weightedMeasure n) := by sorry
