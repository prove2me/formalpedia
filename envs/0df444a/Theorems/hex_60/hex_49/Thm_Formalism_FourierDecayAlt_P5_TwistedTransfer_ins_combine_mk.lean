-- Prove2me | Theorems.hex_60.hex_49.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_ins_combine_mk
-- name    : Formalism.FourierDecayAlt.P5.TwistedTransfer.ins_combine_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:41:09.44725+00:00
-- url     : https://prove2.me/theorems/6049e945-d5fd-5e6c-a3c2-41db61988dff
-- title:
--   Twisted Transfer: ins combine mk
-- statement:
--   The Twisted Transfer construction uses the ins combine mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsCombineMk.lean#L93-L95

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

theorem Formalism.FourierDecayAlt.P5.TwistedTransfer.ins_combine_mk (a : S) (p k : SlopeTestRemainingChoices S A) (hk : FreeOf a k) (x y z w : SlopeTestRemainingChoices S A) :
    p + k * ins a !![x, y; z, w] = ins a !![p + k * x, k * y; k * z, p + k * w] := by sorry
