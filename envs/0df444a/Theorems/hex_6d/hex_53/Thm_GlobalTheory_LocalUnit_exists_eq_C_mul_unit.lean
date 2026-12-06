-- Prove2me | Theorems.hex_6d.hex_53.Thm_GlobalTheory_LocalUnit_exists_eq_C_mul_unit
-- name    : GlobalTheory.LocalUnit.exists_eq_C_mul_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:28.155421+00:00
-- url     : https://prove2.me/theorems/6d531dab-5251-510e-9efa-a46ea7fefd38
-- title:
--   Local Unit: exists eq C mul unit
-- statement:
--   The Local Unit construction uses the exists eq C mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L141-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L141-L152

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LePreimageOfClosedPoint
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
import Definitions.hex_94.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.LocalUnit
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {σ : Type} [Finite σ]

theorem GlobalTheory.LocalUnit.exists_eq_C_mul_unit [IsAlgClosed C] [IsLocalRing O] (hv : v.Integers O) {F G : MvPowerSeries σ O} {c : O}
    (hc : c ≠ 0) (h : F * G = MvPowerSeries.C c) :
    ∃ U : MvPowerSeries σ O, IsUnit U ∧ F = MvPowerSeries.C (constantCoeff F) * U := by sorry
