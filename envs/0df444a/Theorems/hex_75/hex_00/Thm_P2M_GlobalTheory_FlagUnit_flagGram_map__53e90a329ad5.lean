-- Prove2me | Theorems.hex_75.hex_00.Thm_P2M_GlobalTheory_FlagUnit_flagGram_map__53e90a329ad5
-- name    : P2M_GlobalTheory_FlagUnit_flagGram_map__53e90a329ad5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:12:13.951792+00:00
-- url     : https://prove2.me/theorems/75001afe-92b3-5cf3-9685-ba6d0d9587f2
-- title:
--   P2 M Global Theory Flag Unit flag Gram map  53e90a329ad5: P2 M Global Theory Flag Unit flag Gram map  53e90a329ad5
-- statement:
--   The P2 M Global Theory Flag Unit flag Gram map  53e90a329ad5 construction uses the P2 M Global Theory Flag Unit flag Gram map  53e90a329ad5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryLiftedFlagBasisReduceModLevel.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryLiftedFlagBasisReduceModLevel.lean#L9-L11

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_fa.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryLiftedFlagBasisReduceModLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagUnit

theorem P2M_GlobalTheory_FlagUnit_flagGram_map__53e90a329ad5 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (n ρ k : ℕ) :
    (flagGram A n ρ k).map f = flagGram B n ρ k := by sorry

alias «GlobalTheory».«FlagUnit».«flagGram_map'» := P2M_GlobalTheory_FlagUnit_flagGram_map__53e90a329ad5
