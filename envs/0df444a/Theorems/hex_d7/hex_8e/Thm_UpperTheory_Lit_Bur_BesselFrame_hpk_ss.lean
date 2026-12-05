-- Prove2me | Theorems.hex_d7.hex_8e.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ss
-- name    : UpperTheory.Lit.Bur.BesselFrame.hpk_ss
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:42:49.803293+00:00
-- url     : https://prove2.me/theorems/d78e4a66-5504-5e1c-8dc9-8a2ccdc1f8e0
-- title:
--   Bessel Frame: hpk ss
-- statement:
--   The Bessel Frame construction uses the hpk ss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L124-L126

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

theorem UpperTheory.Lit.Bur.BesselFrame.hpk_ss (a b : Fin r) : Hpk m r (esI m r a) (esI m r b) = 0 := by sorry
