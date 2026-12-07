-- Prove2me | Theorems.hex_7f.hex_32.Thm_GlobalTheory_ThK_ConeEuler_UnitsOpen_isOpen_integral_everywhere
-- name    : GlobalTheory.ThK.ConeEuler.UnitsOpen.isOpen_integral_everywhere
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:29.718495+00:00
-- url     : https://prove2.me/theorems/7f32c29f-fc44-5161-8ef9-1dc13ceacc6b
-- title:
--   Units Open: is Open integral everywhere
-- statement:
--   The Units Open construction uses the is Open integral everywhere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitIdelesOpen.lean#L32-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitIdelesOpen.lean#L32-L78

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler GlobalTheory.ThK.ConeEuler.UnitsOpen
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.ConeEuler.UnitsOpen.isOpen_integral_everywhere : IsOpen {z : AE F E | ∀ v : Pl F, compFin F E v z ∈ intLoc F E v} := by sorry
