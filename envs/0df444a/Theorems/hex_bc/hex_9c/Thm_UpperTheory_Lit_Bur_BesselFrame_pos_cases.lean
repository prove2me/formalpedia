-- Prove2me | Theorems.hex_bc.hex_9c.Thm_UpperTheory_Lit_Bur_BesselFrame_pos_cases
-- name    : UpperTheory.Lit.Bur.BesselFrame.pos_cases
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:43:16.960171+00:00
-- url     : https://prove2.me/theorems/bc9cfee6-85be-5882-9a98-eb08fcce4746
-- title:
--   Bessel Frame: pos cases
-- statement:
--   The Bessel Frame construction uses the pos cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L48-L59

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

theorem UpperTheory.Lit.Bur.BesselFrame.pos_cases {m r : ℕ} (j : Fin (2 * r + m + 1)) :
    (∃ a, j = Formalism.QuantumDeterminants.eI m r a) ∨ (∃ a, j = PI.HwUniqW.bl m r a) ∨
      j = Formalism.QuantumDeterminants.wI m r (Fin.last m) ∨ ∃ a, j = Formalism.QuantumDeterminants.esI m r a := by sorry
