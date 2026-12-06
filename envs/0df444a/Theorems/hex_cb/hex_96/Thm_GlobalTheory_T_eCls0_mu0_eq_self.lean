-- Prove2me | Theorems.hex_cb.hex_96.Thm_GlobalTheory_T_eCls0_mu0_eq_self
-- name    : GlobalTheory.T.eCls0_mu0_eq_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:06:18.517714+00:00
-- url     : https://prove2.me/theorems/cb96c895-201a-5b2f-96d7-b742c19c41da
-- title:
--   T: e Cls0 mu0 eq self
-- statement:
--   The T construction uses the e Cls0 mu0 eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassEquivReferenceTupleEqSelfStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassEquivReferenceTupleEqSelfStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassEquivReferenceTupleEqSelf
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_96.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassEquivReferenceTupleEqSelfStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eCls0_mu0_eq_self : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (u : B.Word) (c : (I.stp u I.mu0 0).Cl), I.eCls0 l u I.mu0 c = c := by sorry
