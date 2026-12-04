-- Prove2me | Theorems.hex_af.hex_2c.Thm_GlobalTheory_Mem_Col2_TC_stepBefore_cl_nonempty
-- name    : GlobalTheory.Mem.Col2.TC.stepBefore_cl_nonempty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:37:45.728483+00:00
-- url     : https://prove2.me/theorems/af2cb876-fc65-5e47-adf4-95f68d72fd7e
-- title:
--   TC: step Before cl nonempty
-- statement:
--   The TC construction uses the step Before cl nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepBeforeClNonempty.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepBeforeClNonempty.lean#L11-L24

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianStepLevelOfChartFormsLevel
import Definitions.hex_16.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedTopLevelChain
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepBeforeClNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section

theorem GlobalTheory.Mem.Col2.TC.stepBefore_cl_nonempty {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (u : B.Word) :
    Nonempty (I.stp u I.mu0 (B.R.m - 1)).Cl := by sorry
