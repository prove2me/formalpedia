-- Prove2me | Theorems.hex_68.hex_3e.Thm_CVQKD_Heterodyne_rawDensity_covariance
-- name    : CVQKD.Heterodyne.rawDensity_covariance
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:25.15924+00:00
-- url     : https://prove2.me/theorems/683ecfa0-1fbb-5f79-b1e4-32b0090c85ce
-- title:
--   raw Density covariance (Heterodyne.Density)
-- statement:
--   In the `CVQKD.Heterodyne.Density` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Heterodyne.rawDensity_covariance`) establishes the following result: Exact covariance of the actual uncut optical density in both records.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 14 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Heterodyne.rawDensity_covariance` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Heterodyne.rawDensity_covariance (n : ℕ) (U : ModeUnitary n) (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) : rawDensity n (sandwichMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap ρ) z = rawDensity n ρ ((recordAction n U).symm z)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Heterodyne/Density.lean#L162-L177

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The literal ordinary heterodyne output density, retaining the entire Eve
Hilbert space and both honest continuous records. Acceptance is subnormalized. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.Invariant CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 800000

theorem CVQKD.Heterodyne.rawDensity_covariance (n : ℕ) (U : ModeUnitary n)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    rawDensity n (sandwichMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap ρ) z =
      rawDensity n ρ ((recordAction n U).symm z) := by sorry
