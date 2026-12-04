-- Prove2me | Theorems.hex_7b.hex_90.Thm_P2M_GlobalTheory_FormsLocus__SpecIso_inv_comp_specMap_appTop_4b7992935e6b
-- name    : P2M_GlobalTheory_FormsLocus__SpecIso_inv_comp_specMap_appTop_4b7992935e6b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:02:00.25469+00:00
-- url     : https://prove2.me/theorems/7b90165c-8d8b-5bf2-8d51-6f4872c7fc9b
-- title:
--   P2 M Global Theory Forms Locus  Spec Iso inv comp spec Map app Top 4b7992935e6b: P2 M Global Theory Forms Locus  Spec Iso inv comp spec Map app Top 4b7992935e6b
-- statement:
--   The P2 M Global Theory Forms Locus  Spec Iso inv comp spec Map app Top 4b7992935e6b construction uses the P2 M Global Theory Forms Locus  Spec Iso inv comp spec Map app Top 4b7992935e6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixInductionTransvectionDiagonal.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixInductionTransvectionDiagonal.lean#L14-L18

import Mathlib
import Definitions.hex_a3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixInductionTransvectionDiagonal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.FormsLocus

theorem P2M_GlobalTheory_FormsLocus__SpecIso_inv_comp_specMap_appTop_4b7992935e6b {W : Scheme.{0}} {A B : CommRingCat.{0}} (g : W ⟶ Spec B)
    (f : A ⟶ B) :
    (Scheme.ΓSpecIso A).inv ≫ (g ≫ Spec.map f).appTop =
      f ≫ (Scheme.ΓSpecIso B).inv ≫ g.appTop := by sorry

alias «GlobalTheory».«FormsLocus».«ΓSpecIso_inv_comp_specMap_appTop» := P2M_GlobalTheory_FormsLocus__SpecIso_inv_comp_specMap_appTop_4b7992935e6b
