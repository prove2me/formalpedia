-- Prove2me | Theorems.hex_6d.hex_2f.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_symm
-- name    : UpperTheory.Lit.Bur.BesselFrame.hpk_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:42:51.923167+00:00
-- url     : https://prove2.me/theorems/6d2fa161-8934-549e-9a9d-5beda3581b7d
-- title:
--   Bessel Frame: hpk symm
-- statement:
--   The Bessel Frame construction uses the hpk symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L157-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L157-L161

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BesselFrame

theorem UpperTheory.Lit.Bur.BesselFrame.hpk_symm {m r : ℕ} (i j : Fin (2 * r + m + 1)) :
    Formalism.QuantumDeterminants.Hpk m r j i = star (Formalism.QuantumDeterminants.Hpk m r i j) := by sorry
