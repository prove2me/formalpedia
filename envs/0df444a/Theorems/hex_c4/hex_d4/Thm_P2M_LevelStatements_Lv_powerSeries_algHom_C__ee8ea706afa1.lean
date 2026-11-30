-- Prove2me | Theorems.hex_c4.hex_d4.Thm_P2M_LevelStatements_Lv_powerSeries_algHom_C__ee8ea706afa1
-- name    : P2M_LevelStatements_Lv_powerSeries_algHom_C__ee8ea706afa1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:09:58.763951+00:00
-- url     : https://prove2.me/theorems/c4d47f70-0873-476b-931b-e9fece47e59f
-- title:
--   P2 M Level Statements Lv power Series alg Hom C  ee8ea706afa1: P2 M Level Statements Lv power Series alg Hom C  ee8ea706afa1
-- statement:
--   The P2 M Level Statements Lv power Series alg Hom C  ee8ea706afa1 construction uses the P2 M Level Statements Lv power Series alg Hom C  ee8ea706afa1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PsCoprimeDvdSub.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PsCoprimeDvdSub.lean#L9-L16

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing

theorem P2M_LevelStatements_Lv_powerSeries_algHom_C__ee8ea706afa1 {O : Type} [CommRing O] (ψ : PowerSeries O →ₐ[O] PowerSeries O) (c : O) :
    ψ (C c) = C c := by sorry

alias «LevelStatements».«Lv».«powerSeries_algHom_C'» := P2M_LevelStatements_Lv_powerSeries_algHom_C__ee8ea706afa1
