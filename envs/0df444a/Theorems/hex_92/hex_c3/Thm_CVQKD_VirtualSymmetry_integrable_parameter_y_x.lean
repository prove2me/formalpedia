-- Prove2me | Theorems.hex_92.hex_c3.Thm_CVQKD_VirtualSymmetry_integrable_parameter_y_x
-- name    : CVQKD.VirtualSymmetry.integrable_parameter_y_x
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:40.743186+00:00
-- url     : https://prove2.me/theorems/92c32d19-7c49-5845-bae8-b75fd73e6457
-- title:
--   integrable parameter y x (VirtualSymmetry.ComponentAveragingBase)
-- statement:
--   In the `CVQKD.VirtualSymmetry.ComponentAveragingBase` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.VirtualSymmetry.integrable_parameter_y_x`) establishes the following result: Reassociate the original parameter-X-Y joint field before taking X fibers.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.integrable_parameter_y_x` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.VirtualSymmetry.integrable_parameter_y_x {f : P × (X × Y) → V} (hf : Integrable f (μ.prod (ν.prod κ))) : Integrable (fun q : (P × Y) × X => f (q.1.1, (q.2, q.1.2))) ((μ.prod κ).prod ν)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/ComponentAveragingBase.lean#L48-L56

import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference

noncomputable section
/-! Finite-copy integrals and compressed component certificates. Compression
is applied after the unchanged full coherent input and after full component
witnesses; every average below is a genuine finite-dimensional integral. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace Filter
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne
variable {P X Y V I : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure P} {ν : Measure X} {κ : Measure Y}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Fintype I] [DecidableEq I]
variable [SFinite μ] [SFinite ν] [SFinite κ]
omit [NormedSpace ℝ V] [CompleteSpace V]

theorem CVQKD.VirtualSymmetry.integrable_parameter_y_x {f : P × (X × Y) → V}
    (hf : Integrable f (μ.prod (ν.prod κ))) :
    Integrable (fun q : (P × Y) × X => f (q.1.1, (q.2, q.1.2)))
      ((μ.prod κ).prod ν) := by sorry
