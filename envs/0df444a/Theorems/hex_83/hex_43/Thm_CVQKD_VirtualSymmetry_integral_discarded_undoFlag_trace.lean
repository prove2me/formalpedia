-- Prove2me | Theorems.hex_83.hex_43.Thm_CVQKD_VirtualSymmetry_integral_discarded_undoFlag_trace
-- name    : CVQKD.VirtualSymmetry.integral_discarded_undoFlag_trace
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:22.548314+00:00
-- url     : https://prove2.me/theorems/8343ba28-eeb8-59a2-81be-eaacfb4d4511
-- title:
--   integral discarded undo Flag trace (VirtualSymmetry.FlagUndo)
-- statement:
--   In the `CVQKD.VirtualSymmetry.FlagUndo` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.VirtualSymmetry.integral_discarded_undoFlag_trace`) establishes the formalized property **integral discarded undo Flag trace** within the virtual Gaussian symmetrization and canonical physical-transport comparisons framework.
--
--   Module context: Controlled changes of both continuous honest records, with exact classical flag blocks. Reference blocks may be correlated with the Gaussian component and have arbitrary subnormalized masses. No block trace is divided out.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 9 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.integral_discarded_undoFlag_trace` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.VirtualSymmetry.integral_discarded_undoFlag_trace (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n) (f : J → Outcome n × Outcome n → HermitianTC E) (hf : ∀ j, Integrable (fun z => realTrace (f j z)) (volume.prod volume)) : (∫ z, realTrace (discardFlag (undoFlag n U f z)) ∂volume.prod volume) = ∫ z, realTrace (flaggedField f z) ∂volume.prod volume`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/FlagUndo.lean#L121-L127

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Controlled changes of both continuous honest records, with exact classical
flag blocks. Reference blocks may be correlated with the Gaussian component
and have arbitrary subnormalized masses. No block trace is divided out. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.VirtualSymmetry.integral_discarded_undoFlag_trace (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, Integrable (fun z => realTrace (f j z)) (volume.prod volume)) :
    (∫ z, realTrace (discardFlag (undoFlag n U f z)) ∂volume.prod volume) =
      ∫ z, realTrace (flaggedField f z) ∂volume.prod volume := by sorry
