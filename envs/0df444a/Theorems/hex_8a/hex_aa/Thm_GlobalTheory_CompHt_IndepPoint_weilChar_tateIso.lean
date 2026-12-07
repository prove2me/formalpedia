-- Prove2me | Theorems.hex_8a.hex_aa.Thm_GlobalTheory_CompHt_IndepPoint_weilChar_tateIso
-- name    : GlobalTheory.CompHt.IndepPoint.weilChar_tateIso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:44:56.435705+00:00
-- url     : https://prove2.me/theorems/8aaaf149-d573-5107-9889-d3f8526f9bb3
-- title:
--   Indep Point: weil Char tate Iso
-- statement:
--   The Indep Point construction uses the weil Char tate Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumBLieMemHtLatIffOfPointOver.lean#L69-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumBLieMemHtLatIffOfPointOver.lean#L69-L83

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomExtOfGrpPullback
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Definitions.hex_a4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumBLieMemHtLatIffOfPointOver
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
open GlobalTheory.KernelNoTorsion
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.IndepPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] {P P' : Point p v O Λ}
variable [IsAlgClosed C] [CharZero C]
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O]
omit [Algebra ℤ_[p] O]

theorem GlobalTheory.CompHt.IndepPoint.weilChar_tateIso (α : P.A.A ≅ P'.A.A) [IsMonHom α.hom] (hL : LBIso P.A.L (P'.A.L.pull α.hom.left))
    (g : P.G ⟶ P'.G) (hgen : α.hom.left ≫ P'.gen = P.gen ≫ g.left) (t : P.T) {n : ℕ}
    {d : torsion P.Gt (p ^ n) ⟶ torsion P'.Gt (p ^ n)}
    (hd : ∀ (R : Type) [CommRing R] [Algebra O R] (hR : IsNilpotent (p : R)) (w : specO O R ⟶ torsion P.Gt (p ^ n)),
      P'.cmp R hR (w ≫ d ≫ torsion.ι P'.Gt (p ^ n)) = P.cmp R hR (w ≫ torsion.ι P.Gt (p ^ n)) ≫ g) :
    (P.weilChar t).χ n = d ≫ (P'.weilChar (tateIso p α t)).χ n := by sorry
