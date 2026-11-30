-- Prove2me | Theorems.hex_6a.hex_d9.Thm_P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_cup1_mk__eq_mp_mul_7d72e11967b8
-- name    : P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_cup1_mk__eq_mp_mul_7d72e11967b8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:09.677385+00:00
-- url     : https://prove2.me/theorems/6ad93ba2-b5d2-592a-9725-adc00e5a6293
-- title:
--   P2 M Global Theory Companion Theory Hopf C Dict Cup cup1 mk  eq mp mul 7d72e11967b8: P2 M Global Theory Companion Theory Hopf C Dict Cup cup1 mk  eq mp mul 7d72e11967b8
-- statement:
--   The P2 M Global Theory Companion Theory Hopf C Dict Cup cup1 mk  eq mp mul 7d72e11967b8 construction uses the P2 M Global Theory Companion Theory Hopf C Dict Cup cup1 mk  eq mp mul 7d72e11967b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupProductCompatibleWithComparison.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupProductCompatibleWithComparison.lean#L45-L57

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

theorem P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_cup1_mk__eq_mp_mul_7d72e11967b8 (x x' : Cn F 1) {T T' T'' : C} (φ : T ⟶ T') (ψ : T' ⟶ T'')
    (y : F.obj T') (y' : F.obj T'') (hy : x (ComposableArrows.mk₁ φ) = y)
    (hy' : x' (ComposableArrows.mk₁ ψ) = y') :
    cup1 F 1 x x' (ComposableArrows.mk₂ φ ψ) = mp F ψ y * y' := by sorry

alias «GlobalTheory».«CompanionTheory».«HopfC».«DictCup».«cup1_mk₂_eq_mp_mul» := P2M_GlobalTheory_CompanionTheory_HopfC_DictCup_cup1_mk__eq_mp_mul_7d72e11967b8
