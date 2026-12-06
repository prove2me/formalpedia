-- Prove2me | Theorems.hex_c4.hex_f1.Thm_GlobalTheory_InertLagInd_invOf_two_mem
-- name    : GlobalTheory.InertLagInd.invOf_two_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:17:48.917876+00:00
-- url     : https://prove2.me/theorems/c4f1fb69-7f5b-59d0-b585-3298285c4938
-- title:
--   Inert Lag Ind: inv Of two mem
-- statement:
--   The Inert Lag Ind construction uses the inv Of two mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalIntegralHeisenbergTranslateIntegralIndic.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalIntegralHeisenbergTranslateIntegralIndic.lean#L14-L22

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalIntegralHeisenbergTranslateIntegralIndic
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertLagInd
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {κ : Type} [Fintype κ]

theorem GlobalTheory.InertLagInd.invOf_two_mem (h : (2 : 𝓞 F) ∉ v.asIdeal) : ⅟(2 : Fv F v) ∈ v.adicCompletionIntegers F := by sorry
