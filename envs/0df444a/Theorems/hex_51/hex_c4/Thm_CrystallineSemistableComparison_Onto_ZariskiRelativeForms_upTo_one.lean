-- Prove2me | Theorems.hex_51.hex_c4.Thm_CrystallineSemistableComparison_Onto_ZariskiRelativeForms_upTo_one
-- name    : CrystallineSemistableComparison.Onto.ZariskiRelativeForms.upTo_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:52:03.813443+00:00
-- url     : https://prove2.me/theorems/51c4f1dc-23df-5cc0-aa72-a0a7e6524fc4
-- title:
--   Zariski Relative Forms: up To one
-- statement:
--   The Zariski Relative Forms construction uses the up To one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarRelOf.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarRelOf.lean#L27-L29

import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_c6.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarRelOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.ZariskiRelativeForms
open AffineRelativeForms
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R)

theorem CrystallineSemistableComparison.Onto.ZariskiRelativeForms.upTo_one {M N : Type 1} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
    CrystallineSemistableComparison.UpTo (1 : R) f ↔ Function.Bijective f := by sorry
