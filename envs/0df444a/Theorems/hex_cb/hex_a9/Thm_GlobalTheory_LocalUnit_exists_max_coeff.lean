-- Prove2me | Theorems.hex_cb.hex_a9.Thm_GlobalTheory_LocalUnit_exists_max_coeff
-- name    : GlobalTheory.LocalUnit.exists_max_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:43.85267+00:00
-- url     : https://prove2.me/theorems/cba9603a-7702-55fe-a673-358276a7107c
-- title:
--   Local Unit: exists max coeff
-- statement:
--   The Local Unit construction uses the exists max coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L21-L39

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

theorem GlobalTheory.LocalUnit.exists_max_coeff (hv : v.Integers O) {t : O} (ht : v (algebraMap O C t) < 1) (H : MvPowerSeries σ O)
    (h0 : constantCoeff H ≠ 0) :
    ∃ m₀, ∀ m, v (algebraMap O C (coeff m (rescale (fun _ => t) H))) ≤
      v (algebraMap O C (coeff m₀ (rescale (fun _ => t) H))) := by sorry
