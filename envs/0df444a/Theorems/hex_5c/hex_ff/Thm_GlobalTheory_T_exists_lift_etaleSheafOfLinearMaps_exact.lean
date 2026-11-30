-- Prove2me | Theorems.hex_5c.hex_ff.Thm_GlobalTheory_T_exists_lift_etaleSheafOfLinearMaps_exact
-- name    : GlobalTheory.T.exists_lift_etaleSheafOfLinearMaps_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:57:05.973047+00:00
-- url     : https://prove2.me/theorems/5cff9bf4-90a6-59f7-8cda-857e050fb9fd
-- title:
--   T: exists lift etale Sheaf Of Linear Maps exact
-- statement:
--   The T construction uses the exists lift etale Sheaf Of Linear Maps exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftEtaleSheafOfLinearMapsExactStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftEtaleSheafOfLinearMapsExactStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ea.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftEtaleSheafOfLinearMapsExact
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_56.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftEtaleSheafOfLinearMapsExactStatement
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

theorem GlobalTheory.T.exists_lift_etaleSheafOfLinearMaps_exact : ∀ (R : Type) [CommRing R] (J X : Shv R), Module.Injective (ULift.{1} R) (X ⟶ J) → ∀ (A B C : ModuleCat.{1} (ULift.{1} R)) (u : A ⟶ B) (v : B ⟶ C), (∀ b, v.hom b = 0 → ∃ a, u.hom a = b) → ∀ f : X ⟶ (homSh J).obj (op B), f ≫ (homSh J).map u.op = 0 → ∃ g : X ⟶ (homSh J).obj (op C), g ≫ (homSh J).map v.op = f := by sorry
