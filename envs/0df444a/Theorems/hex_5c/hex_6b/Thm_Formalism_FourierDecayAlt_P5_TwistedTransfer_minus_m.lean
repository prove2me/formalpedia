-- Prove2me | Theorems.hex_5c.hex_6b.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_minus_m
-- name    : Formalism.FourierDecayAlt.P5.TwistedTransfer.minus_m
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:07:49.27876+00:00
-- url     : https://prove2.me/theorems/5c6b8b0b-bf9f-58bc-9315-124ff1e39142
-- title:
--   Twisted Transfer: minus m
-- statement:
--   The Twisted Transfer construction uses the minus m property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L322-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L322-L353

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
variable (hW : WaveHyp L st f fi s) (fw : Fr.FrameData S A) (hF : Fr.IsFrame L fw) (a : S)
  (Ya : ℂ) (m0 : Ya ∈ fw.inv)
  (ihx : ∀ Y, Commute (io f : SlopeTestRemainingChoices S A) (fw.x Y))
  (ihl : ∀ Y ∈ fw.inv, Tw f fi s (fw.l L Y))
include hW hF m0 ihx ihl
omit m0

theorem Formalism.FourierDecayAlt.P5.TwistedTransfer.minus_m (ihc : Commute (io f : SlopeTestRemainingChoices S A) fw.c) (mm1 : Ya - 1 ∈ fw.inv) : Tw f fi (star s) (fw.m L Ya) := by sorry
