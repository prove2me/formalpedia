-- Prove2me | Theorems.hex_7b.hex_a0.Thm_P2M_GlobalTheory_CompanionTheory_HopfC_mk__comp_functor_073e767d5139
-- name    : P2M_GlobalTheory_CompanionTheory_HopfC_mk__comp_functor_073e767d5139
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:10:50.142129+00:00
-- url     : https://prove2.me/theorems/7ba07bc9-5537-5a71-a638-ae7b8c2d828f
-- title:
--   P2 M Global Theory Companion Theory Hopf C mk  comp functor 073e767d5139: P2 M Global Theory Companion Theory Hopf C mk  comp functor 073e767d5139
-- statement:
--   The P2 M Global Theory Companion Theory Hopf C mk  comp functor 073e767d5139 construction uses the P2 M Global Theory Companion Theory Hopf C mk  comp functor 073e767d5139 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeComparisonIndependentOfChoice.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeComparisonIndependentOfChoice.lean#L11-L13

import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_ed.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeComparisonIndependentOfChoice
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC

theorem P2M_GlobalTheory_CompanionTheory_HopfC_mk__comp_functor_073e767d5139 {C D : Type} [Category.{0} C] [Category.{0} D] (G : C ⥤ D) {T T' : C} (φ : T ⟶ T') :
    (ComposableArrows.mk₁ φ ⋙ G : ComposableArrows D 1) = ComposableArrows.mk₁ (G.map φ) := by sorry

alias «GlobalTheory».«CompanionTheory».«HopfC».«mk₁_comp_functor» := P2M_GlobalTheory_CompanionTheory_HopfC_mk__comp_functor_073e767d5139
