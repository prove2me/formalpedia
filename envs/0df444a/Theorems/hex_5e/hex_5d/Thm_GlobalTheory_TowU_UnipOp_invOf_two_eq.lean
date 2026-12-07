-- Prove2me | Theorems.hex_5e.hex_5d.Thm_GlobalTheory_TowU_UnipOp_invOf_two_eq
-- name    : GlobalTheory.TowU.UnipOp.invOf_two_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:17:55.794899+00:00
-- url     : https://prove2.me/theorems/5e5d9a4a-f044-5aa4-9e7d-ff04b25e10d2
-- title:
--   Unip Op: inv Of two eq
-- statement:
--   The Unip Op construction uses the inv Of two eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDarbouxChangeOperatorWithDoubleLowerUnipot.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDarbouxChangeOperatorWithDoubleLowerUnipot.lean#L23-L26

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDarbouxChangeOperatorWithDoubleLowerUnipot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
noncomputable section
open GlobalTheory GlobalTheory.TowU GlobalTheory.TowU.UnipOp
open GlobalTheory.AdelicSvNQuad GlobalTheory.AdelicSvN
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TowU.UnipOp.invOf_two_eq : (⅟(2 : AF F)) = algebraMap F (AF F) (2⁻¹) := by sorry
