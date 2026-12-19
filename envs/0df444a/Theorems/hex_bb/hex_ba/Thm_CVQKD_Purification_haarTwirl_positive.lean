-- Prove2me | Theorems.hex_bb.hex_ba.Thm_CVQKD_Purification_haarTwirl_positive
-- name    : CVQKD.Purification.haarTwirl_positive
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:40.15374+00:00
-- url     : https://prove2.me/theorems/bbba923f-9561-5b66-8705-346145942f25
-- title:
--   haar Twirl positive (Purification.FiniteTwirl)
-- statement:
--   In the `CVQKD.Purification.FiniteTwirl` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.haarTwirl_positive`) establishes the formalized property **haar Twirl positive** within the purification, Haar twirling, and completely positive map constructions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.haarTwirl_positive` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.haarTwirl_positive (hW : Continuous W) {M : Matrix I I ℂ} (hM : M.PosSemidef) : (haarTwirl μ W M).PosSemidef`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/FiniteTwirl.lean#L82-L85

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b4.hex_49.Def_CVQKD_Purification_FiniteConvexity
import Definitions.hex_b6.hex_b5.Def_CVQKD_Purification_FiniteTwirl
import Definitions.hex_f8.hex_d4.Def_CVQKD_Purification_HaarMeasure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Set MeasureTheory Matrix
open CVQKD
open CVQKD.Purification
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (W : G →* Matrix.unitaryGroup I ℂ)
omit [IsTopologicalGroup G] [SecondCountableTopology G]

theorem CVQKD.Purification.haarTwirl_positive (hW : Continuous W) {M : Matrix I I ℂ} (hM : M.PosSemidef) :
    (haarTwirl μ W M).PosSemidef := by sorry
