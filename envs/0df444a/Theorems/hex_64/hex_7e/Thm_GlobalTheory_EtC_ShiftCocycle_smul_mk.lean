-- Prove2me | Theorems.hex_64.hex_7e.Thm_GlobalTheory_EtC_ShiftCocycle_smul_mk
-- name    : GlobalTheory.EtC.ShiftCocycle.smul_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:25.207332+00:00
-- url     : https://prove2.me/theorems/647e49a1-65a6-5767-b651-5ec4b32b6ad7
-- title:
--   Shift Cocycle: smul mk
-- statement:
--   The Shift Cocycle construction uses the smul mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleEqChainMapShiftCompatClasses.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleEqChainMapShiftCompatClasses.lean#L86-L90

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleEqChainMapShiftCompatClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ShiftCocycle
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

theorem GlobalTheory.EtC.ShiftCocycle.smul_mk {K L : CochainComplex C ℤ} {n : ℤ} (u : ℤˣ) (z : Cocycle K L n) :
    CohomologyClass.mk (u • z) = u • CohomologyClass.mk z := by sorry
