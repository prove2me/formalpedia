-- Prove2me | Theorems.hex_6c.hex_6f.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_l0_add_kapL_eq
-- name    : Formalism.FourierDecayAlt.P5.TwistedTransfer.io_l0_add_kapL_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:42:47.173463+00:00
-- url     : https://prove2.me/theorems/6c6fa51f-baa2-4d31-b804-e0f4378c932a
-- title:
--   Twisted Transfer: io l0 add kap L eq
-- statement:
--   The Twisted Transfer construction uses the io l0 add kap L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L156-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L156-L180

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
variable (hW : WaveHyp L st f fi s) (fw : Fr.FrameData S A) (hF : Fr.IsFrame L fw)
  (ihx : ∀ Y, Commute (io f : SlopeTestRemainingChoices S A) (fw.x Y)) (ihl : ∀ Y ∈ fw.inv, Tw f fi s (fw.l L Y))
include hW hF ihx ihl
omit ihx ihl

theorem Formalism.FourierDecayAlt.P5.TwistedTransfer.io_l0_add_kapL_eq : ∀ Y, ∀ Ya ∈ fw.inv, io (L.l0 Y) + Fr.kapL L * (fw.xi Ya * fw.ee Y * fw.x Ya) =
    fw.xi Ya * fw.l L Y * fw.x Ya := by sorry
