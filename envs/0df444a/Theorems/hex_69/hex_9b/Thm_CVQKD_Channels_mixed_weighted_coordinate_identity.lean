-- Prove2me | Theorems.hex_69.hex_9b.Thm_CVQKD_Channels_mixed_weighted_coordinate_identity
-- name    : CVQKD.Channels.mixed_weighted_coordinate_identity
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:16.677586+00:00
-- url     : https://prove2.me/theorems/699ba31a-8ca0-5d6c-813d-041e5ca9f1e6
-- title:
--   mixed weighted coordinate identity (Channels.PM)
-- statement:
--   In the `CVQKD.Channels.PM` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Channels.mixed_weighted_coordinate_identity`) establishes the formalized property **mixed weighted coordinate identity** within the whole-block trace-class CPTP attack channels and prepare-and-measure density models framework.
--
--   Module context: Direct mixed-state prepare-and-measure bridge for whole-block Schrödinger CPTP maps into Bob and arbitrary complete separable Eve. All states and record densities are the actual trace-class operators; no dilation is supplied.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 8 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Channels.mixed_weighted_coordinate_identity` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Channels.mixed_weighted_coordinate_identity (n : ℕ) (p : Parameter) (N : BlockChannel n E) (w : Records n → ℝ) : (fun z => p.val ^ (2 * n) • (w ((recordPreparation n p).symm (recordPreparation n p z)) • mixedModulationDensity n p N (recordPreparation n p z))) = (fun z => w z • mixedPMDensity n p N z)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/PM.lean#L145-L153

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_f1.hex_86.Def_CVQKD_Channels_SourceConvergence
import Definitions.hex_d7.hex_bb.Def_CVQKD_Parallel_SourceReplacement_Coordinates
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Direct mixed-state prepare-and-measure bridge for whole-block Schrödinger
CPTP maps into Bob and arbitrary complete separable Eve. All states and record
densities are the actual trace-class operators; no dilation is supplied. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E]
omit [SeparableSpace E]

theorem CVQKD.Channels.mixed_weighted_coordinate_identity (n : ℕ) (p : Parameter) (N : BlockChannel n E)
    (w : Records n → ℝ) :
    (fun z => p.val ^ (2 * n) •
      (w ((recordPreparation n p).symm (recordPreparation n p z)) •
        mixedModulationDensity n p N (recordPreparation n p z))) =
      (fun z => w z • mixedPMDensity n p N z) := by sorry
