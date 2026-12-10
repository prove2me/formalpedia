-- Prove2me | Theorems.hex_d5.hex_62.Thm_P2M_GlobalTheory_PointMap_al__adjT_homC_3ba6ef9a1f69
-- name    : P2M_GlobalTheory_PointMap_al__adjT_homC_3ba6ef9a1f69
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T19:35:51.506479+00:00
-- url     : https://prove2.me/theorems/d56263a1-0155-572e-9b71-48616eaaf61b
-- title:
--   P2 M Global Theory Point Map al  adj T hom C 3ba6ef9a1f69: P2 M Global Theory Point Map al  adj T hom C 3ba6ef9a1f69
-- statement:
--   The P2 M Global Theory Point Map al  adj T hom C 3ba6ef9a1f69 construction uses the P2 M Global Theory Point Map al  adj T hom C 3ba6ef9a1f69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodPointDimOne.lean#L192-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodPointDimOne.lean#L192-L194

import Mathlib
import Definitions.hex_8e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairTAdjTLeft
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_1c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallDual
import Definitions.hex_85.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodPointDimOne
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.TorusTateLie
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PointMap
variable {Λ : Type} [CommRing Λ] [StarRing Λ] {p : ℕ} [Fact p.Prime] {C : Type} [Field C]
  {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C] (hv : v.Integers O) (ε : Eps p C) {R : Type}
  [CommRing R] (j : R →+* O) {B B' B'' : Out.PolAV (Sp R)} (o : B.OAct Λ) (o' : B'.OAct Λ) (o'' : B''.OAct Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable [IsAlgClosed C] [CharZero C] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C]
variable {f : B.A ⟶ B'.A} [IsMonHom f]
omit [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C]

theorem P2M_GlobalTheory_PointMap_al__adjT_homC_3ba6ef9a1f69 (t : (goodPoint hv ε j B' o').T) (x : LieG (goodPoint hv ε j B o).Gt) :
    ((goodPoint hv ε j B o).al₀ (adjT _ _ (homC hv ε j o o' f) t)).1 x = ((goodPoint hv ε j B' o').al₀ t).1 (homLie hv ε j o o' f x) := by sorry

alias «GlobalTheory».«PointMap».«al₀_adjT_homC» := P2M_GlobalTheory_PointMap_al__adjT_homC_3ba6ef9a1f69
