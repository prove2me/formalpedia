-- Prove2me | Theorems.hex_8d.hex_b3.Thm_GlobalTheory_SchAFactor_goodAt_zero
-- name    : GlobalTheory.SchAFactor.goodAt_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:26:36.256012+00:00
-- url     : https://prove2.me/theorems/8db3dc8f-62d2-5493-af5d-284dff925bc7
-- title:
--   Sch AFactor: good At zero
-- statement:
--   The Sch AFactor construction uses the good At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFunctionFactorizesAlmostAll.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFunctionFactorizesAlmostAll.lean#L56-L57

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_32.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsIntegers
import Definitions.hex_60.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionFactorizesAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SchAFactor
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.SchAFactor.goodAt_zero (v : Pl F) : GoodAt v (0 : (κ → AF F) → ℂ) := by sorry
