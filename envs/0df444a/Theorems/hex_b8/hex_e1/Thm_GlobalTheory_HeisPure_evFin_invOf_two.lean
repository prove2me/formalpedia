-- Prove2me | Theorems.hex_b8.hex_e1.Thm_GlobalTheory_HeisPure_evFin_invOf_two
-- name    : GlobalTheory.HeisPure.evFin_invOf_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T22:22:08.856527+00:00
-- url     : https://prove2.me/theorems/b8e1ed72-9268-594d-8f62-cc668248e66d
-- title:
--   Heis Pure: ev Fin inv Of two
-- statement:
--   The Heis Pure construction uses the ev Fin inv Of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilActionRestrictedProduct.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilActionRestrictedProduct.lean#L17-L19

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
import Definitions.hex_75.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterAlmostUnramified
import Definitions.hex_5f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionRestrictedProduct
import Theorems.hex_a0.hex_d9.Thm_GlobalTheory_VacAny_evFin_invOf_two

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
open GlobalTheory GlobalTheory.HeisPure
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HeisPure.evFin_invOf_two (v : Pl F) {_ : Invertible (2 : Fv F v)} : evFin F v (⅟(2 : AF F)) = ⅟(2 : Fv F v) := by sorry
