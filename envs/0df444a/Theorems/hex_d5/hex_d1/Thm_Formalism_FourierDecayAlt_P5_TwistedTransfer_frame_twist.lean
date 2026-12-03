-- Prove2me | Theorems.hex_d5.hex_d1.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_frame_twist
-- name    : Formalism.FourierDecayAlt.P5.TwistedTransfer.frame_twist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:11:26.368153+00:00
-- url     : https://prove2.me/theorems/d5d13bce-5c8b-5522-8a35-a50ceab62842
-- title:
--   Twisted Transfer: frame twist
-- statement:
--   The Twisted Transfer construction uses the frame twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L386-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L386-L444

import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {L : R.LevelData A r} {st : Fr.Start A} {f fi : A} {s : ℂ}

theorem Formalism.FourierDecayAlt.P5.TwistedTransfer.frame_twist (hL : Fr.IsStarLevel L) (hst : Fr.IsLevelStart L st) (hW : WaveHyp L st f fi s) :
    ∀ w : List (Letter ℂ S), Fr.admitted st w →
      (∀ Y, Commute (io f : SlopeTestRemainingChoices S A) ((Fr.ofWord L st w).x Y)) ∧
      Commute (io f : SlopeTestRemainingChoices S A) (Fr.ofWord L st w).c ∧
      (∀ Y ∈ (Fr.ofWord L st w).inv, Tw f fi s ((Fr.ofWord L st w).l L Y)) ∧
      (Fr.ofWord L st w).F * Vw f s w = io f * (Fr.ofWord L st w).F := by sorry
