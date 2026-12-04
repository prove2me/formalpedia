-- Prove2me | Theorems.hex_4f.hex_8a.Thm_GlobalTheory_CompanionTheory_HopfC_ShMul_shuffle_cup1_product_formula
-- name    : GlobalTheory.CompanionTheory.HopfC.ShMul.shuffle_cup1_product_formula
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:59:05.614827+00:00
-- url     : https://prove2.me/theorems/4f8ae6fc-b24b-53a6-93d6-7eb3970bb16c
-- title:
--   Sh Mul: shuffle cup1 product formula
-- statement:
--   The Sh Mul construction uses the shuffle cup1 product formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShuffleCup1FormulaPositiveDegree.lean#L33-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShuffleCup1FormulaPositiveDegree.lean#L33-L61

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_6f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1FormulaPositiveDegree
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.ShMul

theorem GlobalTheory.CompanionTheory.HopfC.ShMul.shuffle_cup1_product_formula {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) (n : ℕ)
    (u : Cn (box F) 1) (w : Cn (box F) (n + 1)) :
    Sh F (n + 1) (cup1 (box F) (n + 1) u w) =
      bv F OrderHom.id (cst 1 0) u * bv F (cst (n + 1) 1) OrderHom.id w -
        bv F (cst 1 0) (fr n) u * prB F (dl 0) (Sh F n w) := by sorry
