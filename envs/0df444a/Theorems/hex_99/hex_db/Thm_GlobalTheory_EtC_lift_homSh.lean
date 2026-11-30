-- Prove2me | Theorems.hex_99.hex_db.Thm_GlobalTheory_EtC_lift_homSh
-- name    : GlobalTheory.EtC.lift_homSh
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:01.213138+00:00
-- url     : https://prove2.me/theorems/99dbfdf3-474f-5ab1-84d3-457fc72d791b
-- title:
--   Et C: lift hom Sh
-- statement:
--   The Et C construction uses the lift hom Sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftEtaleSheafOfLinearMapsExact.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftEtaleSheafOfLinearMapsExact.lean#L28-L39

import Mathlib
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_1c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSheafHomLinearMapsSheafCurryEquivStatement
import Definitions.hex_ea.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftEtaleSheafOfLinearMapsExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.lift_homSh : ∀ (R : Type) [CommRing R] (J X : Shv R), Module.Injective (ULift.{1} R) (X ⟶ J) → ∀ (A B C : ModuleCat.{1} (ULift.{1} R)) (u : A ⟶ B) (v : B ⟶ C), (∀ b, v.hom b = 0 → ∃ a, u.hom a = b) → ∀ f : X ⟶ (homSh J).obj (op B), f ≫ (homSh J).map u.op = 0 → ∃ g : X ⟶ (homSh J).obj (op C), g ≫ (homSh J).map v.op = f := by sorry
