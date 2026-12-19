-- Prove2me | Theorems.hex_59.hex_3f.Thm_CVQKD_Parallel_Reconciliation_softDensity_integrable
-- name    : CVQKD.Parallel.Reconciliation.softDensity_integrable
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:52.871637+00:00
-- url     : https://prove2.me/theorems/593fc603-363d-53f1-a258-780e5e9b0dd9
-- title:
--   soft Density integrable (Parallel.Reconciliation.PrehashActual)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashActual` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.Reconciliation.softDensity_integrable`) establishes the formalized property **soft Density integrable** within the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing framework.
--
--   Module context: Actual dimension-eight soft announcements applied to a full continuous XYE witness. The finite honest extension retains the entire original record until later decoder/acceptance selection. The reference is the explicit mixture of the literal finite Gaussian cell masses.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 11 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.softDensity_integrable` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.Reconciliation.softDensity_integrable (n : ℕ) (hn : 4 ∣ n) (q : Quantization) {w : Records n → HermitianTC E} (hw : Integrable w (recordMeasure n)) (z : RawTargets n) (c : Announcement n q) : Integrable (softDensity n hn q w z c) (recordMeasure n)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashActual.lean#L34-L43

import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Actual dimension-eight soft announcements applied to a full continuous
XYE witness. The finite honest extension retains the entire original record
until later decoder/acceptance selection. The reference is the explicit
mixture of the literal finite Gaussian cell masses. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
set_option linter.unusedSectionVars false

theorem CVQKD.Parallel.Reconciliation.softDensity_integrable (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {w : Records n → HermitianTC E} (hw : Integrable w (recordMeasure n))
    (z : RawTargets n) (c : Announcement n q) :
    Integrable (softDensity n hn q w z c) (recordMeasure n) := by sorry
