-- Prove2me | Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_P_ses_cochains
-- name    : CrystallineSemistableComparison.P.ses_cochains
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:20.024138+00:00
-- url     : https://prove2.me/theorems/63656beb-e44c-5b5e-960a-53e7a986b177
-- title:
--   P: ses cochains
-- statement:
--   The P construction uses the ses cochains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L565-L576
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L565-L576

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison.CechClassBoundaries

theorem CrystallineSemistableComparison.P.ses_cochains : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃), (∀ T, Function.Injective (α.app T).hom) → (∀ T, Function.Exact (α.app T).hom (β.app T).hom) → (∀ T, Function.Surjective (β.app T).hom) → (∀ n, Function.Injective ((Mor.ofNatTrans α).hom.f n)) ∧ (∀ n, Function.Exact ((Mor.ofNatTrans α).hom.f n) ((Mor.ofNatTrans β).hom.f n)) ∧ ∀ n, Function.Surjective ((Mor.ofNatTrans β).hom.f n) := by sorry
