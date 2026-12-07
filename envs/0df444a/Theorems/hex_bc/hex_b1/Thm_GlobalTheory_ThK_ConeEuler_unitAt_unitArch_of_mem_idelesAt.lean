-- Prove2me | Theorems.hex_bc.hex_b1.Thm_GlobalTheory_ThK_ConeEuler_unitAt_unitArch_of_mem_idelesAt
-- name    : GlobalTheory.ThK.ConeEuler.unitAt_unitArch_of_mem_idelesAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:42:20.480412+00:00
-- url     : https://prove2.me/theorems/bcb104df-e242-55f3-93e7-9d7ea8028d34
-- title:
--   Cone Euler: unit At unit Arch of mem ideles At
-- statement:
--   The Cone Euler construction uses the unit At unit Arch of mem ideles At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtUnitArchOfMemIdelesAt.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtUnitArchOfMemIdelesAt.lean#L32-L42

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_d4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtUnitArchOfMemIdelesAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.ConeEuler.unitAt_unitArch_of_mem_idelesAt (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (l : (AE F E)ˣ) :
    (∀ v : Pl F, l ∈ idelesAt E (evFin F v) → unitAt E v l = l ∧ unitArch F E l = 1 ∧ ∀ w : Pl F, w ≠ v → unitAt E w l = 1) ∧
    (l ∈ idelesAt E (evI F) → unitArch F E l = l ∧ ∀ v : Pl F, unitAt E v l = 1) := by sorry
