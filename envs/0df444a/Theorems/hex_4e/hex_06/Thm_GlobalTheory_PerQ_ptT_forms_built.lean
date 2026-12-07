-- Prove2me | Theorems.hex_4e.hex_06.Thm_GlobalTheory_PerQ_ptT_forms_built
-- name    : GlobalTheory.PerQ.ptT_forms_built
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:54:41.601013+00:00
-- url     : https://prove2.me/theorems/4e0618eb-34d9-51ae-974c-eebfd7be85e0
-- title:
--   Per Q: pt T forms built
-- statement:
--   The Per Q construction uses the pt T forms built property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EvaluationMapTrueChainFormsToForms.lean#L9-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EvaluationMapTrueChainFormsToForms.lean#L9-L56

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_90.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueWeightsEqDescentShiftedWeightsInterlaceStatement
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_a5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BranchingOk
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToForms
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

theorem GlobalTheory.PerQ.ptT_forms_built : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l) (u : B.Word) (a : I.ι), (∀ φ ∈ ((I.tw l l0 Z).fm u a).Fi B.R.m, GlobalTheory.PerQ.PtT (I.rec7 l Z) u a φ ∈ ((I.tw l l0 Z).fm u a).ptC) ∧ ((I.rec7 l Z).fm u).SgInterlace := by sorry
