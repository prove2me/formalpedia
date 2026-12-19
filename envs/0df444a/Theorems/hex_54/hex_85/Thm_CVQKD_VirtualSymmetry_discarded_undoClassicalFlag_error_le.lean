-- Prove2me | Theorems.hex_54.hex_85.Thm_CVQKD_VirtualSymmetry_discarded_undoClassicalFlag_error_le
-- name    : CVQKD.VirtualSymmetry.discarded_undoClassicalFlag_error_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:23.002891+00:00
-- url     : https://prove2.me/theorems/5485df78-3458-50bc-a078-85e2f14c1ce5
-- title:
--   discarded undo Classical Flag error le (VirtualSymmetry.FlagUndo)
-- statement:
--   In the `CVQKD.VirtualSymmetry.FlagUndo` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.VirtualSymmetry.discarded_undoClassicalFlag_error_le`) establishes the formalized property **discarded undo Classical Flag error le** within the virtual Gaussian symmetrization and canonical physical-transport comparisons framework.
--
--   Module context: Controlled changes of both continuous honest records, with exact classical flag blocks. Reference blocks may be correlated with the Gaussian component and have arbitrary subnormalized masses. No block trace is divided out.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 12 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.discarded_undoClassicalFlag_error_le` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.VirtualSymmetry.discarded_undoClassicalFlag_error_le (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n) (F G : Outcome n × Outcome n → HermitianTC (Blocks J E)) (hF : AEStronglyMeasurable F (volume.prod volume)) (hG : AEStronglyMeasurable G (volume.prod volume)) (hFG : Integrable (fun z => ‖F z - G z‖) (volume.prod volume)) (hcF : ∀ᵐ z ∂volume.prod volume, FlagDiagonal (toTC (F z))) (hcG : ∀ᵐ z ∂volume....`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/FlagUndo.lean#L250-L270

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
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

theorem CVQKD.VirtualSymmetry.discarded_undoClassicalFlag_error_le (n : ℕ)
    (U : J → CVQKD.Invariant.ModeUnitary n)
    (F G : Outcome n × Outcome n → HermitianTC (Blocks J E))
    (hF : AEStronglyMeasurable F (volume.prod volume))
    (hG : AEStronglyMeasurable G (volume.prod volume))
    (hFG : Integrable (fun z => ‖F z - G z‖) (volume.prod volume))
    (hcF : ∀ᵐ z ∂volume.prod volume, FlagDiagonal (toTC (F z)))
    (hcG : ∀ᵐ z ∂volume.prod volume, FlagDiagonal (toTC (G z))) :
    (∫ z, ‖discardFlag (undoClassicalFlag n U F z) - discardFlag (undoClassicalFlag n U G z)‖
      ∂volume.prod volume) ≤ ∫ z, ‖F z - G z‖ ∂volume.prod volume := by sorry
