-- Prove2me | Theorems.hex_7a.hex_fc.Thm_GlobalTheory_PerQ_lowerTieTwAt_all
-- name    : GlobalTheory.PerQ.lowerTieTwAt_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:44:29.830434+00:00
-- url     : https://prove2.me/theorems/7afc2b05-2349-5f85-bb9d-320ad44611f2
-- title:
--   Per Q: lower Tie Tw At all
-- statement:
--   The Per Q construction uses the lower Tie Tw At all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedEvaluationBranchingAllTuplesTrueColumns.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedEvaluationBranchingAllTuplesTrueColumns.lean#L8-L10

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_a5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToFormsStatement
import Definitions.hex_ed.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralCoordinatesTwistedTrueChainStatement
import Definitions.hex_64.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedEvaluationBranchingAllTuplesTrueColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.PerQ.lowerTieTwAt_all : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l) (u : B.Word) (a : I.ι), GlobalTheory.PerQ.LowerTieTwAt (I.rec7 l Z) (I.tw l l0 Z) u a := by sorry
