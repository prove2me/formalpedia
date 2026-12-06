-- Prove2me | Theorems.hex_ac.hex_46.Thm_GlobalTheory_LocalUnit_exists_complete
-- name    : GlobalTheory.LocalUnit.exists_complete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:23.440261+00:00
-- url     : https://prove2.me/theorems/ac4681a0-c4fc-5e4a-ab75-4b6c1a08e30e
-- title:
--   Local Unit: exists complete
-- statement:
--   The Local Unit construction uses the exists complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L199-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L199-L209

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
variable {O : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B]

theorem GlobalTheory.LocalUnit.exists_complete [IsLocalRing O] [IsLocalRing B] [Module.Finite O B] [Module.Flat O B] (I : Ideal O)
    [hO : IsAdicComplete I O] (hI : IsLocalRing.maximalIdeal O ≤ I.radical) (ψ : B →ₐ[O] O) :
    ∃ J : Ideal B, IsAdicComplete J B ∧ RingHom.ker ψ ≤ J := by sorry
