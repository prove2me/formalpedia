-- Prove2me | Theorems.hex_d7.hex_1e.Thm_GlobalTheory_LocalUnit_coeff_rescale_const
-- name    : GlobalTheory.LocalUnit.coeff_rescale_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:08:02.277099+00:00
-- url     : https://prove2.me/theorems/d71efdb0-5829-524b-86aa-f23faa6c4cc7
-- title:
--   Local Unit: coeff rescale const
-- statement:
--   The Local Unit construction uses the coeff rescale const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L17-L19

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
omit [Finite σ]

theorem GlobalTheory.LocalUnit.coeff_rescale_const (t : O) (H : MvPowerSeries σ O) (m : σ →₀ ℕ) :
    coeff m (rescale (fun _ => t) H) = t ^ m.degree * coeff m H := by sorry
