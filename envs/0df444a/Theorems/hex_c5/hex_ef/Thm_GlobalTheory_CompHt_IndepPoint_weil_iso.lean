-- Prove2me | Theorems.hex_c5.hex_ef.Thm_GlobalTheory_CompHt_IndepPoint_weil_iso
-- name    : GlobalTheory.CompHt.IndepPoint.weil_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:44:00.481149+00:00
-- url     : https://prove2.me/theorems/c5ef0de3-e8c4-5d97-9dd0-f3a47ad5732d
-- title:
--   Indep Point: weil iso
-- statement:
--   The Indep Point construction uses the weil iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumBLieMemHtLatIffOfPointOver.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumBLieMemHtLatIffOfPointOver.lean#L55-L63

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomExtOfGrpPullback
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Definitions.hex_a4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumBLieMemHtLatIffOfPointOver
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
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

theorem GlobalTheory.CompHt.IndepPoint.weil_iso {A B : Out.PolAV (Sp C)} (α : A.A ≅ B.A) [IsMonHom α.hom] (hL : LBIso A.L (B.L.pull α.hom.left))
    {k : ℕ} (hk : 1 ≤ k) {z s : ChTor.Pts A.A} (hz : z ^ k = 1) (hs : s ^ k = 1) :
    weil B k (z ≫ α.hom) (s ≫ α.hom) = weil A k z s := by sorry
