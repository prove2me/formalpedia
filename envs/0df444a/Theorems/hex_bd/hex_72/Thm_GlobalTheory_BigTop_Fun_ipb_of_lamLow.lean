-- Prove2me | Theorems.hex_bd.hex_72.Thm_GlobalTheory_BigTop_Fun_ipb_of_lamLow
-- name    : GlobalTheory.BigTop.Fun.ipb_of_lamLow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T21:08:08.703697+00:00
-- url     : https://prove2.me/theorems/bd723c6d-bdf8-5ad4-b607-eff079965b0e
-- title:
--   Fun: ipb of lam Low
-- statement:
--   The Fun construction uses the ipb of lam Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LambdaLowGivesFirstIdentity.lean#L71-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LambdaLowGivesFirstIdentity.lean#L71-L137

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_a8.hex_f0.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafIPOfTwoConstants
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_cb.hex_43.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_HalfNorm
import Definitions.hex_3a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaLowGivesFirstIdentity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun
open GlobalTheory.BigTop.Fun.IPbProof

theorem GlobalTheory.BigTop.Fun.ipb_of_lamLow : GlobalTheory.BigTop.LamLow → IPb := by sorry
