-- Prove2me | Theorems.hex_61.hex_49.Thm_CVQKD_Discrete_OpticalTilt_bad_bound
-- name    : CVQKD.Discrete.OpticalTilt.bad_bound
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:11.539188+00:00
-- url     : https://prove2.me/theorems/61492ef1-0759-5ace-81c9-4b49abb7dc5a
-- title:
--   bad bound (Discrete.Protocol.Transfer)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Transfer` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.OpticalTilt.bad_bound`) establishes the formalized property **bad bound** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: The full physical bad-score estimate for any measurable part of the compact coherent resolution. The coefficient norm remains local.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 12, importing 15 definition bundles and 8 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.OpticalTilt.bad_bound` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.OpticalTilt.bad_bound (hn : 4 ≤ n) {S : Set ParameterMatrix} (hS : MeasurableSet S) (hin : S ⊆ matrixBall) (b : ParameterMatrix → ℂ) (hb : IntegrableOn b S (manuscriptMeasure n)) (h2 : IntegrableOn (fun X => ‖b X‖ ^ 2) S (manuscriptMeasure n)) (P u : ℝ) (hbad : S ⊆ T.bad n P u) : twoModeForm T.s T.h T.a (physicalEveEquiv n (∫ X in S, b X • normalizedCoherent n X ∂manuscriptMeasure n)) ≤ Real...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Transfer.lean#L34-L59

import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
/-! The full physical bad-score estimate for any measurable part of
the compact coherent resolution. The coefficient norm remains local. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.TraceClass

theorem CVQKD.Discrete.OpticalTilt.bad_bound (hn : 4 ≤ n) {S : Set ParameterMatrix}
    (hS : MeasurableSet S) (hin : S ⊆ matrixBall)
    (b : ParameterMatrix → ℂ) (hb : IntegrableOn b S (manuscriptMeasure n))
    (h2 : IntegrableOn (fun X => ‖b X‖ ^ 2) S (manuscriptMeasure n))
    (P u : ℝ) (hbad : S ⊆ T.bad n P u) :
    twoModeForm T.s T.h T.a (physicalEveEquiv n
      (∫ X in S, b X • normalizedCoherent n X ∂manuscriptMeasure n)) ≤
      Real.exp (-(P+u)) * ∫ X in S, ‖b X‖^2 ∂manuscriptMeasure n := by sorry
