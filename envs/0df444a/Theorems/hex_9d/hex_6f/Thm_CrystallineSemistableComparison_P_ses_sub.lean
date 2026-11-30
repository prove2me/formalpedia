-- Prove2me | Theorems.hex_9d.hex_6f.Thm_CrystallineSemistableComparison_P_ses_sub
-- name    : CrystallineSemistableComparison.P.ses_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:22.523107+00:00
-- url     : https://prove2.me/theorems/9d6f57d8-1bd6-5407-8977-fc0e2ee575cc
-- title:
--   P: ses sub
-- statement:
--   The P construction uses the ses sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L578-L590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L578-L590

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

theorem CrystallineSemistableComparison.P.ses_sub : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F : C ⥤ ModuleCat.{w} R} (S : SubF F), (∀ n, Function.Injective (S.inc.hom.f n)) ∧ (∀ n, Function.Exact (S.inc.hom.f n) (S.proj.hom.f n)) ∧ ∀ n, Function.Surjective (S.proj.hom.f n) := by sorry
