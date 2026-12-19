-- Prove2me | Theorems.hex_4d.hex_25.Thm_CVQKD_VirtualSymmetry_densityIntegral_recordAction_first
-- name    : CVQKD.VirtualSymmetry.densityIntegral_recordAction_first
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:18.922336+00:00
-- url     : https://prove2.me/theorems/4d250ca8-dbbc-5147-beaa-6f5776db2ef0
-- title:
--   density Integral record Action first (VirtualSymmetry.FlagUndo)
-- statement:
--   In the `CVQKD.VirtualSymmetry.FlagUndo` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.VirtualSymmetry.densityIntegral_recordAction_first`) establishes the following result: The same X-marginal change of variables for the actual density-integral representative. Its ambient operator identity is exact on every fiber.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 8 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.densityIntegral_recordAction_first` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.VirtualSymmetry.densityIntegral_recordAction_first (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n) (f : Outcome n × Outcome n → HermitianTC E) (y : Outcome n) : densityIntegral (fun x => f (recordAction n U (x,y))) volume = densityIntegral (fun x => f (x, outcomeAction n U y)) volume`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/FlagUndo.lean#L140-L149

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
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

theorem CVQKD.VirtualSymmetry.densityIntegral_recordAction_first (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n)
    (f : Outcome n × Outcome n → HermitianTC E) (y : Outcome n) :
    densityIntegral (fun x => f (recordAction n U (x,y))) volume =
      densityIntegral (fun x => f (x, outcomeAction n U y)) volume := by sorry
