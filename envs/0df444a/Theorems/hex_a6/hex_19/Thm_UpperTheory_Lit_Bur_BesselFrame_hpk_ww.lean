-- Prove2me | Theorems.hex_a6.hex_19.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ww
-- name    : UpperTheory.Lit.Bur.BesselFrame.hpk_ww
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:43:33.447565+00:00
-- url     : https://prove2.me/theorems/a61998b7-9b55-5010-8dc5-ad0ea9388e65
-- title:
--   Bessel Frame: hpk ww
-- statement:
--   The Bessel Frame construction uses the hpk ww property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L116-L119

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
variable {m r : ℕ}
open Formalism.QuantumDeterminants

theorem UpperTheory.Lit.Bur.BesselFrame.hpk_ww : Hpk m r (wI m r (Fin.last m)) (wI m r (Fin.last m)) = -1 := by sorry
