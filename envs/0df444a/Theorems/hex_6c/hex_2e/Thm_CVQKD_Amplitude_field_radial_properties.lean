-- Prove2me | Theorems.hex_6c.hex_2e.Thm_CVQKD_Amplitude_field_radial_properties
-- name    : CVQKD.Amplitude.field_radial_properties
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:34.623065+00:00
-- url     : https://prove2.me/theorems/6c2e8c3d-632c-51cd-9974-0d42d19f0c41
-- title:
--   field radial properties (Amplitude.Fields)
-- statement:
--   In the `CVQKD.Amplitude.Fields` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.field_radial_properties`) establishes the following result: Scalar rescaling attains subnormalised mass and cannot increase the integrated squared error to an actual field of mass at most one.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.field_radial_properties` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.field_radial_properties {v w : X → H} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) (hvm : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ 1) : (∫ x, ‖fieldScale w μ • w x‖ ^ 2 ∂μ) ≤ 1 ∧ (∫ x, ‖v x - fieldScale w μ • w x‖ ^ 2 ∂μ) ≤ ∫ x, ‖v x - w x‖ ^ 2 ∂μ`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/Fields.lean#L76-L95

import Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
import Definitions.hex_b6.hex_b3.Def_CVQKD_Parallel_ClippingAssembly_Gentle
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt

noncomputable section
/-! Hilbert-vector fields, global radial correction and the unhalved
rank-one distance. No completeness of a trace-class subtype is used. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC CVQKD.Parallel.ClippingAssembly
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace X] {μ : Measure X}

theorem CVQKD.Amplitude.field_radial_properties {v w : X → H} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hvm : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ 1) :
    (∫ x, ‖fieldScale w μ • w x‖ ^ 2 ∂μ) ≤ 1 ∧
    (∫ x, ‖v x - fieldScale w μ • w x‖ ^ 2 ∂μ) ≤
      ∫ x, ‖v x - w x‖ ^ 2 ∂μ := by sorry
