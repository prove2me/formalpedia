-- Prove2me | Theorems.hex_a9.hex_2a.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_cj_kapL_DD
-- name    : Formalism.FourierDecayAlt.P5.TwistedTransfer.cj_kapL_DD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:41:06.099421+00:00
-- url     : https://prove2.me/theorems/a92ae4b4-6eb5-5488-924f-2eb90641e617
-- title:
--   Twisted Transfer: cj kap L DD
-- statement:
--   The Twisted Transfer construction uses the cj kap L DD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L130-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L130-L144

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

theorem Formalism.FourierDecayAlt.P5.TwistedTransfer.cj_kapL_DD : ∀ Y ∈ fw.inv, ∀ Y' ∈ fw.inv,
    cj f fi (Fr.kapL L * fw.DD Y Y') = Fr.kapL L * fw.DD Y Y' := by sorry
