-- Prove2me | Theorems.hex_d1.hex_a9.Thm_GlobalTheory_LocalUnit_constantCoeff_dvd
-- name    : GlobalTheory.LocalUnit.constantCoeff_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:21.168884+00:00
-- url     : https://prove2.me/theorems/d1a91d01-00ad-592e-b18e-b2ba7260adbb
-- title:
--   Local Unit: constant Coeff dvd
-- statement:
--   The Local Unit construction uses the constant Coeff dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L66-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L66-L139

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

theorem GlobalTheory.LocalUnit.constantCoeff_dvd [IsAlgClosed C] [IsLocalRing O] (hv : v.Integers O) {F G : MvPowerSeries σ O} {c : O}
    (hc : c ≠ 0) (h : F * G = MvPowerSeries.C c) (m : σ →₀ ℕ) : constantCoeff F ∣ coeff m F := by sorry
