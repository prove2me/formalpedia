-- Prove2me | Theorems.hex_8a.hex_ed.Thm_CVQKD_Energy_recordAcceptanceWeight_ball
-- name    : CVQKD.Energy.recordAcceptanceWeight_ball
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:31.710479+00:00
-- url     : https://prove2.me/theorems/8aed5137-7fd3-5541-b7a2-c638c31af7de
-- title:
--   record Acceptance Weight ball (Energy.RecordedTruncation)
-- statement:
--   In the `CVQKD.Energy.RecordedTruncation` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.recordAcceptanceWeight_ball`) establishes the formalized property **record Acceptance Weight ball** within the energy-test moment and radial-ball tail estimates framework.
--
--   Module context: Specialization to the unchanged honest records X and Y. The established real isometry `(x,y) ↦ (x,conj y)` supplies both the norm and ordinary-volume identities. The output is exactly the existing acceptedDensity.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.recordAcceptanceWeight_ball` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.recordAcceptanceWeight_ball (n : ℕ) {A : Set (Records n)} {R : ℝ} (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R) : AcceptanceBallBound (ABModes n) R (recordAcceptanceWeight n A)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/RecordedTruncation.lean#L21-L36

import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Specialization to the unchanged honest records X and Y. The established
real isometry `(x,y) ↦ (x,conj y)` supplies both the norm and ordinary-volume
identities. The output is exactly the existing acceptedDensity. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Energy.recordAcceptanceWeight_ball (n : ℕ) {A : Set (Records n)} {R : ℝ}
    (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R) :
    AcceptanceBallBound (ABModes n) R (recordAcceptanceWeight n A) := by sorry
