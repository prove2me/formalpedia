-- Prove2me | Theorems.hex_b3.hex_1b.Thm_GlobalTheory_T_stepZeroFormsIdentification_referenceTuple_eq_self
-- name    : GlobalTheory.T.stepZeroFormsIdentification_referenceTuple_eq_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:10:23.124269+00:00
-- url     : https://prove2.me/theorems/b31b247c-6b36-55b9-9b60-fc009bb8df35
-- title:
--   T: step Zero Forms Identification reference Tuple eq self
-- statement:
--   The T construction uses the step Zero Forms Identification reference Tuple eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroFormsIdentificationReferenceTupleEqSelfStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroFormsIdentificationReferenceTupleEqSelfStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroFormsIdentificationReferenceTupleEqSelf
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_1e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroFormsIdentificationReferenceTupleEqSelfStatement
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

theorem GlobalTheory.T.stepZeroFormsIdentification_referenceTuple_eq_self : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l) (u : B.Word) (x : ((I.fm l u I.mu0).lat 0).V), (l0 u I.mu0).choose x = x := by sorry
