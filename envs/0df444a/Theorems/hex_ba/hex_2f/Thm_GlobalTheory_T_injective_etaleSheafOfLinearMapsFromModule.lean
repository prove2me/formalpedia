-- Prove2me | Theorems.hex_ba.hex_2f.Thm_GlobalTheory_T_injective_etaleSheafOfLinearMapsFromModule
-- name    : GlobalTheory.T.injective_etaleSheafOfLinearMapsFromModule
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:32:22.604524+00:00
-- url     : https://prove2.me/theorems/ba2f7061-423c-54f7-8733-21247999525b
-- title:
--   T: injective etale Sheaf Of Linear Maps From Module
-- statement:
--   The T construction uses the injective etale Sheaf Of Linear Maps From Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveEtaleSheafOfLinearMapsFromModuleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveEtaleSheafOfLinearMapsFromModuleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafOfLinearMapsFromModule
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_e3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafOfLinearMapsFromModuleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.injective_etaleSheafOfLinearMapsFromModule : ∀ (R : Type) [CommRing R] (J : Shv R) [Injective J] (M : ModuleCat.{1} (ULift.{1} R)) [Projective M], Injective ((homSh J).obj (op M)) := by sorry
