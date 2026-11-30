-- Prove2me | Theorems.hex_b1.hex_f0.Thm_P2M_GlobalTheory_ZH_ClassWeight_exists_isActOf__1ef81c5f8cd8
-- name    : P2M_GlobalTheory_ZH_ClassWeight_exists_isActOf__1ef81c5f8cd8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:20.787721+00:00
-- url     : https://prove2.me/theorems/b1f0620a-52b3-55a8-ba5f-7ceea8eb2f82
-- title:
--   P2 M Global Theory ZH Class Weight exists is Act Of  1ef81c5f8cd8: P2 M Global Theory ZH Class Weight exists is Act Of  1ef81c5f8cd8
-- statement:
--   The P2 M Global Theory ZH Class Weight exists is Act Of  1ef81c5f8cd8 construction uses the P2 M Global Theory ZH Class Weight exists is Act Of  1ef81c5f8cd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSymmetricLiftActionGeometricFibre.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSymmetricLiftActionGeometricFibre.lean#L53-L56

import Mathlib
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KfBijective
import Definitions.hex_77.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetricLiftActionGeometricFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.UT GlobalTheory.ZH.ClassWeight
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.ClassWeight
open ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.ThetaPtMove
variable {B B' : Scheme.{0}} {G : Over B} [GrpObj G] {A : Over B'} [GrpObj A]
  {f : B' ⟶ B} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over B'} {T₀ : Over B} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left} {w : LB.Iso L₁ (L₀.pull φ)}

theorem P2M_GlobalTheory_ZH_ClassWeight_exists_isActOf__1ef81c5f8cd8 {L : LB A.left} (hL : L.IsLB) {k : ℤ} (θ : ThetaGrp A L k T)
    (s : LB.Sec (LPow A L k T)) : ∃ s', IsActOf A L k θ s s' := by sorry

alias «GlobalTheory».«ZH».«ClassWeight».«exists_isActOf'» := P2M_GlobalTheory_ZH_ClassWeight_exists_isActOf__1ef81c5f8cd8
