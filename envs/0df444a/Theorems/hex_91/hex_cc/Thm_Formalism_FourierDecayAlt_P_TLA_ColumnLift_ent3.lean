-- Prove2me | Theorems.hex_91.hex_cc.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_ent3
-- name    : Formalism.FourierDecayAlt.P.TLA.ColumnLift.ent3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:03:55.553497+00:00
-- url     : https://prove2.me/theorems/91cc8f45-07e5-5513-8729-81df7c1a289f
-- title:
--   Column Lift: ent3
-- statement:
--   The Column Lift construction uses the ent3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LetterLiftOfParts.lean#L113-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LetterLiftOfParts.lean#L113-L139

import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.ColumnLift
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.TLA.L1
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.TLA.ColumnLift.ent3 {L : LevelData A r} {st : Start A} {n : ℕ} {Lf : ℕ → ℕ → A → Prop} (hS : LiftSys L st n Lf)
    {α β γ : SlopeTestRemainingChoices S A} (hα : kMat st α) (hβ : kMat st β) (hγ : kMat st γ) {u : A} (hu : Lf n (3 * (r + 1) * n) u)
    (e e' : Ix S) : Lf n (7 * (r + 1) * n) ((α * (io u * β - β * io u) * γ : SlopeTestRemainingChoices S A) e e') := by sorry
