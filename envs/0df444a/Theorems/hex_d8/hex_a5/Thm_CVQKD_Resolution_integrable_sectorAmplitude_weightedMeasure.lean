-- Prove2me | Theorems.hex_d8.hex_a5.Thm_CVQKD_Resolution_integrable_sectorAmplitude_weightedMeasure
-- name    : CVQKD.Resolution.integrable_sectorAmplitude_weightedMeasure
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:32.231838+00:00
-- url     : https://prove2.me/theorems/d8a577ed-433f-5543-b3c1-3f8bf91d14c2
-- title:
--   integrable sector Amplitude weighted Measure (Resolution.AmplitudeAnalysis)
-- statement:
--   In the `CVQKD.Resolution.AmplitudeAnalysis` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.integrable_sectorAmplitude_weightedMeasure`) establishes the formalized property **integrable sector Amplitude weighted Measure** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 8 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.integrable_sectorAmplitude_weightedMeasure` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.integrable_sectorAmplitude_weightedMeasure {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (u : PhysicalSpace n) : Integrable (fun A : ParameterMatrix => inner ℂ u (coherentSector n k A)) (weightedMeasure n)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/AmplitudeAnalysis.lean#L39-L51

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_18.hex_74.Def_CVQKD_Resolution_SectorSpan
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.integrable_sectorAmplitude_weightedMeasure {n : ℕ} (hn : 4 ≤ n)
    (k : ℕ) (u : PhysicalSpace n) :
    Integrable (fun A : ParameterMatrix => inner ℂ u (coherentSector n k A))
      (weightedMeasure n) := by sorry
