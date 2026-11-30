-- Prove2me | Theorems.hex_71.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_composableArrows_mk__map_one_two_ff588e23c64c
-- name    : P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_composableArrows_mk__map_one_two_ff588e23c64c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:53.02233+00:00
-- url     : https://prove2.me/theorems/71d240ab-f4bf-589b-bdba-656c4828fdc6
-- title:
--   P2 M Global Theory Companion Theory Hopf C Dict Cup composable Arrows mk  map one two ff588e23c64c: P2 M Global Theory Companion Theory Hopf C Dict Cup composable Arrows mk  map one two ff588e23c64c
-- statement:
--   The P2 M Global Theory Companion Theory Hopf C Dict Cup composable Arrows mk  map one two ff588e23c64c construction uses the P2 M Global Theory Companion Theory Hopf C Dict Cup composable Arrows mk  map one two ff588e23c64c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupProductCompatibleWithComparison.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupProductCompatibleWithComparison.lean#L26-L29

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_d1.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupProductCompatibleWithComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.DictCup
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}

theorem P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_composableArrows_mk__map_one_two_ff588e23c64c {T T' T'' : C} (φ : T ⟶ T') (ψ : T' ⟶ T'') (h : (1 : Fin 3) ⟶ 2) :
    (ComposableArrows.mk₂ φ ψ).map h = ψ := by sorry

alias «GlobalTheory».«CompanionTheory».«HopfC».«DictCup».«composableArrows_mk₂_map_one_two» := P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_composableArrows_mk__map_one_two_ff588e23c64c
