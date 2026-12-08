-- Prove2me | Theorems.hex_7f.hex_eb.Thm_GlobalTheory_PerQ_Co_pendTw_exists
-- name    : GlobalTheory.PerQ.Co.pendTw_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:08:09.399649+00:00
-- url     : https://prove2.me/theorems/7feb73e4-a8af-52b6-9b42-d3083357ba64
-- title:
--   Co: pend Tw exists
-- statement:
--   The Co construction uses the pend Tw exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIntegralCoordinatesTwistedTrueChain.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIntegralCoordinatesTwistedTrueChain.lean#L16-L27

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_3a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoP
import Definitions.hex_dc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCoordsEvaluationLowerRowMapEqTensorBranchinStatement
import Definitions.hex_79.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LastStepIntegralFormLocalCoordsMemIntegralSpanStatement
import Definitions.hex_85.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HyperplaneFormIntegralLocalCoordsMemIntegralSpanStatement
import Definitions.hex_c8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralHyperplaneFormOfLocalCoordsIntegraStatement
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralCoordinatesTwistedTrueChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr
  GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Co

theorem GlobalTheory.PerQ.Co.pendTw_exists : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l))
    (l0 : I.Law0 l) (u : B.Word) (a : I.ι), ∃ P : GlobalTheory.PerQ.PendTw (I.rec7 l Z) (I.tw l l0 Z) u a, ∀ τ,
      P.br τ = brOne ℂ (Formalism.MainNotions.product_first_zeroth_parts.Nm_succ (I.rec7 l Z).R).symm (Formalism.MainNotions.product_first_zeroth_parts.lamTr (I.rec7 l Z) u τ)
        (Formalism.MainNotions.product_first_zeroth_parts.sgTr (I.rec7 l Z) u τ) := by sorry
