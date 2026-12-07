-- Prove2me | Theorems.hex_54.hex_cd.Thm_GlobalTheory_TowU_UnipOp_star_psi
-- name    : GlobalTheory.TowU.UnipOp.star_psi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:18:12.528107+00:00
-- url     : https://prove2.me/theorems/54cdf3ea-8bc6-5cfd-ad37-c96baf5376fa
-- title:
--   Unip Op: star psi
-- statement:
--   The Unip Op construction uses the star psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDarbouxChangeOperatorWithDoubleLowerUnipot.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDarbouxChangeOperatorWithDoubleLowerUnipot.lean#L17-L21

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDarbouxChangeOperatorWithDoubleLowerUnipot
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

theorem GlobalTheory.TowU.UnipOp.star_psi {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (t : AF F) : star (ψ t) = ψ (-t) := by sorry
